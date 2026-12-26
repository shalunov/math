import IU823Address
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500
variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}

open Address
def RawWins (M : Model.{u}) (W : M.obj) (turn : Prop) :=
  ∃ S,
    (∀ p q : Fn M, Inside p → Inside q → ∀ n x, Raw turn p q n x →
      ∃ j : N M, M.atPair S x j.v ∧ ∀ u, M.atPair S x u → u = j.v) ∧
    ∀ p q : Fn M, Inside p → Inside q →
      (∀ n x, Raw turn p q n x →
        M.atPair S x (if turn then p n else q n).v) →
      ((∃ z, pairPlay p q z ∧ M.mem z W) ↔ turn)

def RawAD (M : Model.{u}) := ∀ W,
  (∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z) →
    RawWins M W True ∨ RawWins M W False

theorem raw_wins_iff (M : Model.{u}) (W : M.obj) (turn : Prop) :
    RawWins M W turn ↔ Wins M W turn := by
  constructor
  · rintro ⟨S,h,k⟩
    let s : Fn M := fun i => asN M (read M S (unpack M turn i))
    have hs : Inside s :=
      graph_exists (Num.norm ((V.const _).rd (unpackV _ (Num.norm (V.root _)))))
    refine ⟨s,hs,fun p q hp hq e => k _ _ hp hq ?_⟩
    intro i x r
    obtain ⟨j,hj,ej⟩ := h p q hp hq i x r
    have a : read M S x = j.v := pick_spec (p:=M.atPair S x) hj ej
    have d : s (key turn p q i) = j := by
      unfold s; rw [(link hp hq r).eq,a,asN_v]
    have u : (if turn then p i else q i) = s (key turn p q i) := by
      unfold key
      by_cases ht : turn <;> simpa only [ht,ite_true,ite_false] using e i
    rw [u,d]
    exact hj
  · rintro ⟨s,hs,w⟩
    obtain ⟨D,d⟩ := sep (M:=M) M.omega
      (p:=fun a => ∃ z, Link M turn (asN M a) z)
      (by apply D.ex; apply linkD <;> fd)
    have spec (i : N M) : M.mem i.v D ↔ ∃ z, Link M turn i z := by
      rw [d,asN_v,and_iff_right i.ok]
    obtain ⟨S,e⟩ := replace D
      ((unpackV turn (Num.norm (V.root M))).ord
        (((FnV.fixed hs).call (Num.norm (V.root M))).v))
    have get (p q) (hp : Inside p) (hq : Inside q) (i x) (r : Raw turn p q i x) :
        ∀ y, M.atPair S x y ↔ y = (s (key turn p q i)).v := by
      have l := link hp hq r
      intro y
      rw [Sets.atPair,e]
      constructor
      · rintro ⟨a,ha,g⟩
        obtain ⟨z,l'⟩ := ((d a).mp ha).2
        obtain ⟨u,b⟩ := op_inj (M:=M) g
        rw [l'.eq] at u
        rw [b,(unique l l').mpr u]
      · rintro rfl
        exact ⟨_,(spec _).mpr ⟨_,l⟩,by rw [asN_v,l.eq]⟩
    refine ⟨S,fun p q hp hq i x r => ⟨_,(get p q hp hq i x r _).mpr rfl,
      fun z => (get p q hp hq i x r z).mp⟩,fun p q hp hq h => w _ _ hp hq ?_⟩
    intro i
    obtain ⟨x,g⟩ := raw_exists hp hq turn i
    have a := N.ext ((get p q hp hq i x g _).mp (h i x g))
    unfold key at a
    by_cases ht : turn <;> simpa only [ht,ite_true,ite_false] using a

theorem raw_ad_iff (M : Model.{u}) : RawAD M ↔ AD M := by
  unfold RawAD AD
  exact forall_congr' fun W => imp_congr_right fun _ =>
    or_congr (raw_wins_iff _ _ _) (raw_wins_iff _ _ _)

end IU823FO
