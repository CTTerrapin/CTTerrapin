import Groups.Defs
import Spider6053.Converse

/-! Label multiplicities arise by differentiating the elementary variables
once for each occurrence of a list entry. Equivalently we multiply the usual
coefficient by the product of the factorials of the multiplicities. -/
namespace G45
open MvPolynomial

abbrev Poly := MvPolynomial ℕ ℤ
noncomputable section

def labE (d : ℕ) : Poly := if d=0 then 1 else X d
def labP (n : ℕ) := Spider.ev labE (Spider.pathTerms n)

def mult : List ℕ → ℚ
  | [] => 1
  | d::l => ((l.count d : ℚ)+1) * mult l

def D (M : List ℕ) (f : Poly) : ℚ :=
  ((coeff (M : Multiset ℕ).toFinsupp f : ℤ) : ℚ) * mult M

def pathD (M : List ℕ) : ℚ := D M (labP M.sum)

def cut (s : ℕ) (M : List ℕ) : ℚ :=
  ((cuts M).map fun q => if q.1.sum = s then pathD q.1 * pathD q.2 else 0).sum

end
end G45
