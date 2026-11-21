-- Derivatives at z = 1 of R(P), P = ∑ p_i C_i, for a pairing R vanishing on T:
--   (d/dz)^k [R(P)] (1) = ∑_i (iter_k p)_i (1) · R(C_i)(1),
-- with iter the recursion of the multiplicity estimate for the system on N*/T.
import Mathlib
import ClaudeLean.EFIter
import ClaudeLean.EFBound

set_option linter.deprecated false

noncomputable section

namespace EFun

namespace Frame

namespace Quo

variable {M : Type} [AddCommGroup M] [Module (Polynomial ℚ) M] {X : Frame M}
variable {Ns : Submodule (Polynomial ℚ) M} (S : X.Quo Ns)

theorem deriv_form {R : M → ℂ → ℂ} (hR : R ∈ Rsp X.basic (X.T : Set M))
    (p : Fin S.r → Polynomial ℚ) (k : ℕ) :
    iteratedDeriv k (R (∑ i, p i • S.C i)) 1
      = ∑ i, (iter (cmat S.B) X.i0 (cvec p) k i).eval 1 * R (S.C i) 1 := by
  have hsp : R ∈ pairSpan X.basic := ((mem_Rsp X.basic _ R).mp hR).1
  have hfun : R (∑ i, p i • S.C i) = remainder (cvec p) (S.sol R) :=
    funext (fun z => (S.remainder_sol hsp p z).symm)
  rw [hfun]
  exact iteratedDeriv_remainder_one (cmat S.B) X.i0 (cvec p) (S.sol R) (S.solvesOn hR) k

end Quo

end Frame

end EFun

end
