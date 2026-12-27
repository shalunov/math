import F223Virtual
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}

def Holds (r : Real M) (t p : N M) := lo p = t ∧ InCyl r (hi p)
def packet (r : Real M) (t l : N M) := cp t (Cyl r l)
theorem packet_holds (r : Real M) (t l : N M) : Holds r t (packet r t l) :=
  ⟨lo_cp _ _,by rw [packet,hi_cp]; exact own _ _⟩

/-- This is a single actual child transition. No totality is required of
the code on any spurious edge. -/
def StepAt (B a : N M) (r : Real M) (t : N M) (s : Real M) (u : N M) :=
  let d := dispatch r (command B 0 a t)
  hi (lo d) = u ∧ ∀ i v, (∃ w, Checks (bit r) (hi d) i v w) ↔ v = bit s i

theorem link_sound {t u : N M} (e : StepAt B a₀ x t y u) (p : Holds x t l)
    (h : Link B L a₀ l s) : Holds y u s := by
  obtain ⟨g,j⟩ := e
  obtain ⟨w,h,c⟩ := h
  have d := issue_eq p.2 w
  rw [p.1] at d
  rw [d] at h c
  refine ⟨h.symm.trans g,fun i hi => ?_⟩
  obtain ⟨b,_,k,a⟩ := c i hi
  exact ((j _ _).mp ⟨b,checks_prefix (fun z hz => (p.2 z (tll hz k)).symm) a⟩).symm

theorem finite_witnesses {P : N M → N M → Prop} (d : SeqDef M P)
    (h : ∀ i, i < n → ∃ w, P i w) : ∃ L, ∀ i, i < n → ∃ w, w < L ∧ P i w := by
  have a : Inside (fun i => minim (P i)) := graph_exists
    (minD (P:=fun a => P (asN M a))
      (d (Num.norm (V.root M)).up (Num.norm (V.last _))))
  obtain ⟨k,l⟩ := finite_bound a n
  exact ⟨S k,fun i hi => ⟨_,llt (l i hi) (next k),(min_spec (d.row i) (h i hi)).1⟩⟩

theorem link_complete {t u : N M} (e : StepAt B a₀ x t y u) (p : Holds y u s) :
    ∃ k, ∀ L l, k ≤ L → k ≤ l → Link B L a₀ (packet x t l) s := by
  obtain ⟨g,j⟩ := e
  let d := dispatch x (command B 0 a₀ t)
  let P := fun i w => Checks (bit x) (hi d) i (bit y i) w
  have f : SeqDef M P := fun i w => checksD (RV.const _) (RV.const _) (Num.const _) i w
  obtain ⟨k,b⟩ := finite_witnesses (n:=lo (hi s)) f (fun i _ => (j i _).mpr rfl)
  refine ⟨plus k (width B a₀),fun L l h z => ?_⟩
  have a := packet_holds x t l
  have m : lo (hi (packet x t l)) = l := by rw [packet,hi_cp,Cyl,lo_tab]
  have v : width B a₀ ≤ lo (hi (packet x t l)) := by rw [m]; exact ll (leQ _ _) z
  have eq := issue_eq a.2 v
  rw [a.1] at eq
  refine ⟨v,by rw [eq,g,p.1],fun i hi => ?_⟩
  obtain ⟨w,hw,c⟩ := b i hi
  have r : lo w ≤ lo (IU823FO.hi (packet x t l)) := by
    rw [m]
    exact ll (low_index _) (ll (.inr hw) (ll (leP _ _) z))
  refine ⟨w,tll hw (ll (leP _ _) h),r,?_⟩
  rw [eq,←p.2 i hi]
  exact checks_prefix (fun j hj => a.2 j (tll hj r)) c

theorem link_raise (h : Link B L a₀ l s) (k : L ≤ R) : Link B R a₀ l s := by
  refine ⟨h.1,h.2.1,fun i hi => ?_⟩
  obtain ⟨w,b,d⟩ := h.2.2 i hi
  exact ⟨w,tll b k,d⟩

end IU223FO.Fixed
