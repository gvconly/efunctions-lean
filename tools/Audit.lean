-- Axiom audit and the final statements.  Run from the repository root:
--   lake env lean tools/Audit.lean
-- (tools/build_and_audit.sh does this after the build.)
import ClaudeLean

-- The exponents paper
#print axioms ExpAlpha.measure_theorem
#print axioms ExpAlpha.theoremA
#print axioms ExpAlpha.theoremA_cor
#print axioms ExpAlpha.theoremA_trace_zero
#print axioms ExpAlpha.theoremA_even
#print axioms ExpAlpha.nA_eq_of_trace_ne_zero
#print axioms ExpAlpha.nA_eq_finrank_Ekfun

-- The E-function paper
#print axioms EFun.main_goal
#print axioms EFun.measure_dep
#print axioms EFun.root_measure
#print axioms EFun.problem1_main
#print axioms EFun.problem1_sym_main
#print axioms EFun.n1_le
#print axioms EFun.valAt_mem_conjVals
#print axioms EFun.mono_measure
#print axioms EFun.poly_measure_supp_main
#print axioms EFun.poly_measure_main
#print axioms EFun.dimMono_le
#print axioms EFun.pow_measure_main
#print axioms EFun.pow_measure_indep
#print axioms EFun.pow_measure_transc_main
#print axioms EFun.dimPow_le
#print axioms EFun.dimPow_of_linIndep

-- Theorem 1 and the definitions it uses
#check @EFun.main_goal
#print EFun.MainGoal
#print EFun.Measure
#print EFun.height
#print EFun.val1
#print EFun.ValuesIndependent
#print EFun.IsEFunction
#print EFun.Holonomic
#print EFun.ecoeff
#print EFun.pderiv
-- the two quoted results (hypotheses, not axioms)
#print EFun.SystemInput
#print EFun.MultiplicityInput

-- Theorem 2, Proposition 3, Corollary 4 (Problem 1)
#print EFun.IndepR
#print EFun.RepR
#check @EFun.measure_dep
#check @EFun.root_measure
#print EFun.valAt
#print EFun.efun
#print EFun.cc
#print EFun.conjVals
#print EFun.n1
#check @EFun.problem1_main
#check @EFun.problem1_sym_main
#check @EFun.n1_le
#check @EFun.valAt_mem_conjVals

-- Corollaries 6 and 7 (polynomials in the values)
#print EFun.monoSet
#print EFun.dimMono
#print EFun.degFs
#print EFun.powSet
#print EFun.dimPow
#check @EFun.poly_measure_main
#check @EFun.dimMono_le
#check @EFun.pow_measure_main
#check @EFun.dimPow_le
#check @EFun.dimPow_of_linIndep
#check @EFun.pow_measure_indep
#check @EFun.pow_measure_transc_main
