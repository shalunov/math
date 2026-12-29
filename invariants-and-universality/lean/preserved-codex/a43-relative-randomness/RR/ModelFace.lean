import RR.ModelPatch
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery

variable {w l r t : N M}
namespace Grid
variable (g : Grid n w) (c : Coins m) (b' : Coins w)

def face (n : N M) (z : N M) :=
  (∃ l, l < c.width ∧ z = cp 0 l) ∨
  (∃ i l, i < n ∧ l < b'.width ∧ z = cp (S i) l)

theorem faceD (n : N M) : LocalPred M (face c b' n) := by
  intro Γ A I k
  apply D.or
  · apply D.exN
    let l := Num.norm (V.last A)
    exact (l.lt (Num.const _)).and (k.up.eq ((Num.const _).cp l))
  apply D.exN
  apply D.exN
  let j := (Num.norm (V.last A)).up
  let l := Num.norm (V.last A.up)
  exact (j.lt (Num.const _)).and ((l.lt (Num.const _)).and (k.up.up.eq (j.s.cp l)))

def layout (s j z : N M) :=
  if lo z = 0 then look c.list j else look b'.list (g.get s (pred (lo z)))
def design (s j : N M) := tape (fun z => bit (sample (g.layout c b' s j z)) (hi z))

theorem layoutD {S' J Z : Γ → N M} (s : Num A S') (j : Num A J) (v : Num A Z) :
    Num A (fun t => g.layout c b' (S' t) (J t) (Z t)) :=
  Num.cond (v.lo.eq (Num.const _)) ((Num.const _).look j)
    ((Num.const _).look (g.getD s v.lo.pred))

theorem designD {S' J : Γ → N M} (s : Num A S') (j : Num A J) :
    RV A (fun t => g.design c b' (S' t) (J t)) :=
  let z := Num.norm (V.last A)
  FnV.tape (bitD (sampleD (g.layoutD c b' s.up j.up z)) z.hi)

theorem design_bit (s j i l : N M) :
    bit (g.design c b' s j) (cp i l) =
      bit (sample (if i = 0 then look c.list j else look b'.list (g.get s (pred i)))) l := by
  let z := Num.norm (V.root M)
  have h : Inside (fun z => bit (sample (g.layout c b' s j z)) (hi z)) :=
    graph_exists (bitD (sampleD (g.layoutD c b' (Num.const _) (Num.const _) z)) z.hi)
  rw [design,h.bit_tape,bit_bool,layout,lo_cp,hi_cp]

def digit (d : Coins m) (y : Real M) := index (look d.list) m (Cyl y d.width)

theorem digitD (d : Coins m) {Y : Γ → Real M} (y : RV A Y) :
    Num A (fun z => digit d (Y z)) :=
  (FnV.fixed (index_in (look_in d.list) m)).call (cylD y (Num.const _))

theorem digit_get (d : Coins m) (y : Real M) :
    digit d y < m ∧ look d.list (digit d y) = Cyl y d.width :=
  d.full.recovers ⟨_,rfl⟩

theorem digit_iff (d : Coins m) (a : j < m) (y : Real M) :
    digit d y = j ↔ Cyl y d.width = look d.list j :=
  ⟨fun q => ((digit_get d y).2.symm.trans (congrArg (IU823FO.look d.list) q)),
    fun e => d.full.1 _ _ (digit_get d y).1 a ((digit_get d y).2.trans e)⟩

theorem draw_design {d : Coins m} (a : j < m) (y : Real M) :
    digit d y = j ↔ Agree (sample (look d.list j)) y d.width := by
  rw [digit_iff d a]
  have q := (level_iff _ _).mp (d.full.has a)
  exact ⟨fun h => agreeCyl (by rw [←q,←h];exact own _ _),fun h => (cyl_eq h).symm.trans q.symm⟩

def readsSeeds (s j : N M) (y : Real M) :=
  c.draw y = j ∧ ∀ i, i < n → digit b' (lane (S i) y) = g.get s i

/-- A vector of child draws and the root threshold is exactly one face
condition, applied simultaneously to disjoint addresses on the tape. -/
theorem reads_iff (u : s < volume w n) (v : j < m) (y : Real M) :
    g.readsSeeds c b' s j y ↔ Cell (face c b' n) (g.design c b' s j) y := by
  constructor
  · rintro ⟨e,h⟩ _ (⟨l,t,rfl⟩|⟨i,l,r,t,rfl⟩)
    · rw [design_bit,ite_eq_left rfl,←lane_bit]
      exact (draw_design (d:=c) v (lane 0 y)).mp e _ t
    rw [design_bit,ite_eq_right (sn _),pred_s,←lane_bit]
    have p := (draw_design (d:=b') (g.good u r) (lane (S i) y)).mp (h i r) l t
    exact p
  intro h
  constructor
  · apply (draw_design (d:=c) v (lane 0 y)).mpr
    intro l t
    have z := h _ (.inl ⟨l,t,rfl⟩)
    rw [design_bit,ite_eq_left rfl] at z
    rwa [lane_bit]
  intro i r
  apply (draw_design (d:=b') (g.good u r) (lane (S i) y)).mpr
  intro l t
  have z := h _ (.inr ⟨i,l,r,t,rfl⟩)
  rw [design_bit,ite_eq_right (sn _),pred_s] at z
  rw [lane_bit]
  exact z

end Grid

end Lottery

end Listing
end RR.Internal
