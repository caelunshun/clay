use crate::{
    bool_enum,
    semantic::{
        analysis::borrowck::scopes::{
            CanHoistLocals, MirScopedBranch, RawMirScopedBuilder, TraitCache,
        },
        syntax::{
            MirLocal, MirLocalIdx, MirOperand, MirPlace, MirRvalue, MirScopeIdx, MirSourceInfo,
            MirStmt, MirStmtKind, MirTerminator, MirTerminatorKind, SigTy,
        },
    },
};

bool_enum! {
    pub enum TakenIfEq {
        true => IfTrue;
        false => IfFalse;
    }
}

impl TakenIfEq {
    pub fn to_taken_not_taken<T>(self, blocks: [T; 2]) -> [T; 2] {
        let [taken, not_taken] = blocks;

        match self {
            TakenIfEq::IfTrue => [taken, not_taken],
            TakenIfEq::IfFalse => [not_taken, taken],
        }
    }
}

pub trait MirScopedBuilder<'db: 'a, 'a> {
    fn raw_builder(&mut self) -> &mut RawMirScopedBuilder<'db>;

    fn trait_cache(&mut self) -> &mut TraitCache<'db, 'a>;

    fn push_local(&mut self, in_scope: MirScopeIdx, local: MirLocal<'db>) -> MirLocalIdx {
        let can_omit_drop = self.trait_cache().can_omit_drop(local.ty);

        self.raw_builder()
            .push_local(in_scope, local, can_omit_drop)
    }

    fn can_hoist_local_into(&mut self, in_scope: MirScopeIdx) -> bool {
        self.raw_builder().can_hoist_local_into(in_scope)
    }

    fn push_assign(
        &mut self,
        expected_top: MirScopeIdx,
        source_info: MirSourceInfo<'db>,
        lhs: MirPlace<'db>,
        rhs: MirRvalue<'db>,
    ) {
        self.raw_builder().push_stmt(expected_top, || MirStmt {
            source_info,
            kind: MirStmtKind::Assign(Box::new((lhs, rhs))),
        });
    }

    fn push_discard(
        &mut self,
        expected_top: MirScopeIdx,
        source_info: MirSourceInfo<'db>,
        rhs_ty: SigTy<'db>,
        rhs: MirRvalue<'db>,
    ) {
        self.raw_builder().push_stmt(expected_top, || MirStmt {
            source_info,
            kind: MirStmtKind::Discard(Box::new((rhs_ty, rhs))),
        });
    }

    fn push_call(
        &mut self,
        expected_top: MirScopeIdx,
        source_info: MirSourceInfo<'db>,
        destination: MirPlace<'db>,
        callee: MirOperand<'db>,
        args: impl IntoIterator<Item = MirOperand<'db>>,
    ) {
        self.raw_builder()
            .push_unwind_terminator(expected_top, |target, unwind| MirTerminator {
                debug_scope: expected_top,
                source_info,
                kind: MirTerminatorKind::Call {
                    callee,
                    args: args.into_iter().collect(),
                    destination,
                    target,
                    unwind,
                },
            });
    }

    fn push_unreachable(&mut self, expected_top: MirScopeIdx, source_info: MirSourceInfo<'db>) {
        self.raw_builder()
            .push_unreachable(expected_top, source_info);
    }

    fn push_break(
        &mut self,
        expected_top: MirScopeIdx,
        source_info: MirSourceInfo<'db>,
        target: MirScopeIdx,
    ) {
        self.raw_builder()
            .push_break(expected_top, source_info, target);
    }

    fn push_fallthrough(&mut self, expected_top: MirScopeIdx, source_info: MirSourceInfo<'db>) {
        self.raw_builder()
            .push_break(expected_top, source_info, expected_top);
    }

    fn push_continue(
        &mut self,
        expected_top: MirScopeIdx,
        source_info: MirSourceInfo<'db>,
        target: MirScopeIdx,
    ) {
        self.raw_builder()
            .push_continue(expected_top, source_info, target);
    }

    fn push_return(&mut self, expected_top: MirScopeIdx, source_info: MirSourceInfo<'db>) {
        self.raw_builder()
            .push_break(expected_top, source_info, MirScopeIdx::ENTRY);
    }

    fn push_scope(
        &mut self,
        expected_top: MirScopeIdx,
        source_info: MirSourceInfo<'db>,
        can_hoist_locals: CanHoistLocals,
        f: impl FnOnce(&mut Self, MirScopeIdx),
    ) {
        self.raw_builder().begin_branch(expected_top);

        let MirScopedBranch {
            scope: sub_scope,
            entry: sub_entry,
        } = self
            .raw_builder()
            .add_branch_scope(expected_top, can_hoist_locals);

        f(self, sub_scope);

        self.push_fallthrough(sub_scope, MirSourceInfo::BlockFallthrough);
        self.raw_builder().end_scope(sub_scope);

        self.raw_builder()
            .end_branch(expected_top, || MirTerminator {
                debug_scope: expected_top,
                source_info,
                kind: MirTerminatorKind::Goto(sub_entry),
            });
    }

    fn push_loop(
        &mut self,
        expected_top: MirScopeIdx,
        source_info: MirSourceInfo<'db>,
        can_hoist_locals: CanHoistLocals,
        f: impl FnOnce(&mut Self, MirScopeIdx),
    ) {
        self.push_scope(
            expected_top,
            source_info,
            can_hoist_locals,
            |this, scope| {
                f(this, scope);
                this.push_continue(scope, source_info, scope);
            },
        );
    }

    fn push_if(
        &mut self,
        expected_top: MirScopeIdx,
        source_info: MirSourceInfo<'db>,
        discr: MirOperand<'db>,
        kind: TakenIfEq,
        can_hoist_locals: CanHoistLocals,
        if_taken: impl FnOnce(&mut Self, MirScopeIdx),
    ) {
        self.raw_builder().begin_branch(expected_top);
        let fallthrough = self.raw_builder().add_fallthrough_branch(expected_top);

        let MirScopedBranch {
            scope: sub_scope,
            entry: branch_entry,
        } = self
            .raw_builder()
            .add_branch_scope(expected_top, can_hoist_locals);

        if_taken(self, sub_scope);

        self.push_fallthrough(sub_scope, MirSourceInfo::BlockFallthrough);

        self.raw_builder().end_scope(sub_scope);

        self.raw_builder()
            .end_branch(expected_top, || MirTerminator {
                debug_scope: expected_top,
                source_info,
                kind: MirTerminatorKind::SwitchInt {
                    discr,
                    constants: [1, 0].into(),
                    targets: kind.to_taken_not_taken([branch_entry, fallthrough]).into(),
                },
            });
    }

    fn push_if_else(
        &mut self,
        expected_top: MirScopeIdx,
        source_info: MirSourceInfo<'db>,
        discr: MirOperand<'db>,
        kind: TakenIfEq,
        can_hoist_locals: CanHoistLocals,
        if_taken: impl FnOnce(&mut Self, MirScopeIdx),
        if_not_taken: impl FnOnce(&mut Self, MirScopeIdx),
    ) {
        self.raw_builder().begin_branch(expected_top);

        let MirScopedBranch {
            scope: taken_scope,
            entry: taken_entry,
        } = self
            .raw_builder()
            .add_branch_scope(expected_top, can_hoist_locals);

        if_taken(self, taken_scope);

        self.push_fallthrough(taken_scope, MirSourceInfo::BlockFallthrough);

        self.raw_builder().end_scope(taken_scope);

        let MirScopedBranch {
            scope: not_taken_scope,
            entry: not_taken_entry,
        } = self
            .raw_builder()
            .add_branch_scope(expected_top, can_hoist_locals);

        if_not_taken(self, not_taken_scope);

        self.push_fallthrough(not_taken_scope, MirSourceInfo::BlockFallthrough);

        self.raw_builder().end_scope(not_taken_scope);

        self.raw_builder()
            .end_branch(expected_top, || MirTerminator {
                debug_scope: expected_top,
                source_info,
                kind: MirTerminatorKind::SwitchInt {
                    discr,
                    constants: [1, 0].into(),
                    targets: kind
                        .to_taken_not_taken([taken_entry, not_taken_entry])
                        .into(),
                },
            });
    }
}

pub struct MirScopedBuilderRef<'db, 'a, 'b> {
    pub raw_builder: &'a mut RawMirScopedBuilder<'db>,
    pub trait_cache: &'a mut TraitCache<'db, 'b>,
}

impl<'db, 'b> MirScopedBuilder<'db, 'b> for MirScopedBuilderRef<'db, '_, 'b> {
    fn raw_builder(&mut self) -> &mut RawMirScopedBuilder<'db> {
        self.raw_builder
    }

    fn trait_cache(&mut self) -> &mut TraitCache<'db, 'b> {
        self.trait_cache
    }
}
