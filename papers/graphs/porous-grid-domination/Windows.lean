import Grid
namespace Grid
open Kind

-- No external data are read. Each test is a bounded quantified proposition.
theorem slantWindows : Windows slant 9 21 8 := by native_decide
theorem kingWindows : Windows king 17 27 5 := by native_decide

#print axioms slantWindows
#print axioms kingWindows
end Grid
