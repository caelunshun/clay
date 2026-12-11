use core::fmt;
use std::hash;

pub trait Handle: fmt::Debug + Copy + hash::Hash + Eq {}

impl<T: fmt::Debug + Copy + hash::Hash + Eq> Handle for T {}
