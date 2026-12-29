import RR.ModelSwap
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
variable (g : Grid n w) {R : N M → N M → Prop}

def refresh (i z : N M) := cp (g.set (lo z) i (hi (hi z)))
  (cp (lo (hi z)) (g.get (lo z) i))

theorem refresh_in (i : N M) : Inside (g.refresh i) := by
  let z := Num.norm (V.root M)
  exact graph_exists ((g.setD z.lo (Num.const i) z.hi.hi).cp
    (z.hi.lo.cp (g.getD z.lo (Num.const _))))

theorem refresh_cp (i s j l : N M) :
    g.refresh i (cp s (cp j l)) = cp (g.set s i l) (cp j (g.get s i)) := by
  simp only [refresh,lo_cp,hi_cp]

theorem twice (a : i < n) (u : s < volume w n) (v : l < w) (j : N M) :
    g.refresh i (g.refresh i (cp s (cp j l))) = cp s (cp j l) := by
  rw [refresh_cp,refresh_cp,g.undo u a v,g.selected u a v]

def trialsAt (R : N M → N M → Prop) (i m s : N M) :=
  area m w (fun j l => R (g.set s i l) j)

def spread (R : N M → N M → Prop) (i m : N M) :=
  sigma (volume w n) (g.trialsAt R i m)

theorem trials_in (d : SeqDef M R) (i m : N M) : Inside (g.trialsAt R i m) := by
  apply graph_exists
  apply areaD (F:=fun z j l => R (g.set (asN M z) i l) j) (Num.const _) (Num.const _)
  exact d (g.setD (Num.norm (V.root M)).up.up (Num.const _) (Num.norm (V.last _)))
    (Num.norm (V.last _)).up

theorem spread_card (d : SeqDef M R) (i m : N M) :
    Card (pile (volume w n) (fun s => pile m (fun j l =>
      R (g.set s i l) j ∧ l < w))) (g.spread R i m) := by
  apply pile_card _ (g.trials_in d i m)
  · exact fun s _ => area_card (R:=fun j l => R (g.set s i l) j)
      (fun j l => d (g.setD (Num.const s) (Num.const i) l) j) m w
  intro Γ A X Z x z
  apply D.exN
  apply D.exN
  let j := (Num.norm (V.last A)).up
  let l := Num.norm (V.last A.up)
  exact (j.lt (Num.const m)).and (((d (g.setD x.up.up (Num.const i) l) j).and
    (l.lt (Num.const w))).and (z.up.up.eq (j.cp l)))

theorem independent (d : SeqDef M R) (a : i < n) (m : N M) :
    g.spread R i m = times w (area (volume w n) m R) := by
  have y : SeqDef M (fun j k => R j k ∧ k < m) :=
    fun j k => (d j k).and (k.lt (Num.const _))
  have c := copies_card (Z:=pile (volume w n) (fun j k => R j k ∧ k < m))
    (fun k => pileD (R:=fun j k => R j k ∧ k < m) y (Num.const _) k) (area_card d (volume w n) m) w
  let K := fun z : N M => cp (lo (hi z)) (cp (hi (hi z)) (lo z))
  have v : Inside K := by
    let j := Num.norm (V.root M)
    exact graph_exists (j.hi.lo.cp (j.hi.hi.cp j.lo))
  have q (l s j : N M) : K (cp l (cp s j)) = cp s (cp j l) := by simp only [K,lo_cp,hi_cp]
  have b := c.map v (Q:=pile (volume w n) (fun s => pile m (fun j l => R s j ∧ l < w))) (by
    rintro _ _ ⟨l,_,_,⟨s,j,_,_,rfl⟩,rfl⟩ ⟨l',_,_,⟨s',j',_,_,rfl⟩,rfl⟩ e
    rw [q,q] at e
    obtain ⟨rfl,ej⟩ := cp_inj e
    obtain ⟨rfl,rfl⟩ := cp_inj ej
    rfl) (by
    intro z
    constructor
    · rintro ⟨s,_,u,⟨j,l,v,⟨p,h⟩,rfl⟩,rfl⟩
      exact ⟨_,⟨l,_,h,⟨s,j,u,⟨p,v⟩,rfl⟩,rfl⟩,q ..⟩
    rintro ⟨_,⟨l,_,h,⟨s,j,u,⟨p,v⟩,rfl⟩,rfl⟩,rfl⟩
    rw [q]
    exact ⟨s,_,u,⟨j,l,v,⟨p,h⟩,rfl⟩,rfl⟩)
  apply (g.spread_card d i m).eq
  apply b.map (g.refresh_in i)
  · rintro _ _ ⟨s,_,u,⟨j,l,_,⟨_,h⟩,rfl⟩,rfl⟩ ⟨s',_,u',⟨j',l',_,⟨_,h'⟩,rfl⟩,rfl⟩ e
    exact (g.twice a u h j).symm.trans ((congrArg (g.refresh i) e).trans (g.twice a u' h' j'))
  intro z
  constructor
  · rintro ⟨s,_,u,⟨j,l,v,⟨p,h⟩,rfl⟩,rfl⟩
    refine ⟨g.refresh i (cp s (cp j l)),?_,g.twice a u h j⟩
    rw [refresh_cp]
    exact ⟨_,_,(g.switch u _ h).1,⟨_,_,v,⟨p,g.good u a⟩,rfl⟩,rfl⟩
  rintro ⟨_,⟨s,_,u,⟨j,l,v,⟨p,h⟩,rfl⟩,rfl⟩,rfl⟩
  rw [refresh_cp,pile_iff,pile_iff,g.undo u a h]
  exact ⟨(g.switch u _ h).1,v,p,g.good u a⟩

end Grid

end Lottery

end Listing
end RR.Internal
