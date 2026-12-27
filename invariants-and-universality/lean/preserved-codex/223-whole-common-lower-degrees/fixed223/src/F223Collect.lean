import F223Vote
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

theorem linkD {a i j k : Γ → N M} (B : N M)
    (hl : Num A i) (ha : Num A a) (hp : Num A j) (hq : Num A k) :
    D A (fun x => Link B (i x) (a x) (j x) (k x)) := by
  have d := tests_definable (link_test (o:=fun _ => 0) B Computes.ident.left.left
    Computes.ident.left.right Computes.ident.right.left Computes.ident.right.right)
    ((hl.cp ha).cp (hp.cp hq))
  simpa only [lo_cp,hi_cp] using d

theorem packetD {j : Γ → N M} (x : Real M) (t : N M) (h : Num A j) :
    Num A (fun i => packet x t (j i)) :=
  (Num.const t).cp (cylD (RV.const _) h)

/-- A child vote backed by a marked entry. Both parents may subsequently
supply longer prefixes and larger search bounds. -/
def Can (B n : N M) (x : Real M) (t : N M) (y : Real M) (u a w k : N M) :=
  ∃ j, Mark w j ∧ lo j = n ∧ ∀ L l, k ≤ L → k ≤ l →
    Link B L a (packet x t l) (lo (hi j)) ∧ Link B L a (packet y u l) (hi (hi j))

theorem canD {a j i : Γ → N M} (B n : N M) (x : Real M) (t : N M) (y : Real M) (u : N M)
    (ha : Num A a) (hw : Num A j) (hk : Num A i) :
    D A (fun r => Can B n x t y u (a r) (j r) (i r)) := by
  unfold Can
  apply D.exN
  let s := Num.norm (V.last A)
  apply D.and (markD hw.up s)
  apply D.and (s.lo.eq (Num.const _))
  apply D.allN; apply D.allN
  let l := Num.norm (V.last A.up.up)
  let z := (Num.norm (V.last A.up)).up
  exact (hk.up.up.up.le z).imp ((hk.up.up.up.le l).imp
    ((linkD B z ha.up.up.up (packetD x t l) s.up.up.hi.lo).and
      (linkD B z ha.up.up.up (packetD y u l) s.up.up.hi.hi)))

variable {T U : N M}
theorem can_mono (g : Can B n x T y U a₀ w l) (e : Includes w b) (h : l ≤ R) :
    Can B n x T y U a₀ b R := by
  obtain ⟨j,f,k,i⟩ := g
  exact ⟨j,e.2 j f,k,fun _ _ a v => i _ _ (ll h a) (ll h v)⟩

theorem collect (g : ∀ a, a < m → Seat Q c a →
    ∃ w k, Chart B m Q v₀ w ∧ Can B n x T y U a w k) :
    ∃ w k, Chart B m Q v₀ w ∧ ∀ a, a < m → Seat Q c a →
      Can B n x T y U a w k := by
  let P := fun d => d ≤ m → ∃ w k, Chart B m Q v₀ w ∧
    ∀ a, a < d → Seat Q c a → Can B n x T y U a w k
  suffices P m from this (refl _)
  apply D.ind (r:=P) _ _ _ m
  · unfold P Seat
    repeat' first | with_reducible apply canD | with_reducible apply chartD | fo6
  · exact fun _ => ⟨0,0,fun j hj => (lt0 j (by rwa [lo_zero] at hj)).elim,
      fun a l => (lt0 a l).elim⟩
  intro i ih l
  have e := tll (next i) l
  obtain ⟨w,k,d,h⟩ := ih (.inr e)
  by_cases p : Seat Q c i
  · obtain ⟨b,t,r,s⟩ := g i e p
    obtain ⟨z,j,wz,bz⟩ := unite d r
    refine ⟨z,plus k t,j,fun a ha u => ?_⟩
    rcases ltS.mp ha with rfl|v
    · exact can_mono s bz (leQ _ _)
    exact can_mono (h a v u) wz (leP _ _)
  exact ⟨w,k,d,fun a ha u => h a ((ltS.mp ha).resolve_left (fun r => p (r ▸ u))) u⟩

theorem enlarge (j k : N M) (w : N M) :
    ∃ v, Includes w v ∧ k ≤ lo v ∧ Mark v j ∧ ∀ a, Mark v a → a = j ∨ Mark w a := by
  have d : LocalPred M (fun a => a = j ∨ Mark w a) :=
    fun a => (a.eq (Num.const _)).or (markD (Num.const _) a)
  obtain ⟨v,h,t⟩ := draw (P:=fun a => a = j ∨ Mark w a) (L:=plus (S j) (plus k (lo w))) d
    (fun a l => l.elim (fun e => e.symm ▸ tll (next j) (leP _ _))
      (fun u => tll u.1 (ll (leQ _ _) (leQ _ _))))
  exact ⟨v,⟨by rw [h]; exact ll (leQ _ _) (leQ _ _),fun i g => (t i).mpr (.inr g)⟩,
    by rw [h]; exact ll (leP _ _) (leQ _ _),(t j).mpr (.inl rfl),fun a => (t a).mp⟩

theorem extend_chart {j : N M} (h : Chart B m Q v₀ w) (e : Includes w b)
    (p : ∀ i, Mark b i → i = j ∨ Mark w i) (g : RuleAt B m Q v₀ b j) :
    Chart B m Q v₀ b := by
  intro i a l
  rcases p i ⟨a,l⟩ with rfl|u
  · exact g
  exact rule_mono (chart_at h u) e

end IU223FO.Fixed
