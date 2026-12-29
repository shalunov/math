import RR.ModelSize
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

variable {w l r : N M}

structure Grid (n w : N M) where
  enumer : Fn M
  coded : Inside enumer
  lists : Lists (Box n w) (volume w n) enumer

theorem has_grid (n w : N M) : Nonempty (Grid n w) := by
  obtain ⟨u,h⟩ := box_card w n
  exact ⟨⟨_,fnVal M u,h⟩⟩

namespace Grid

variable (g : Grid n w)
def get (s i : N M) := look (g.enumer s) i
def set (s i l : N M) := index g.enumer (volume w n) (edit n (g.enumer s) i l)

theorem getD {Z I : Γ → N M} (s : Num A Z) (i : Num A I) :
    Num A (fun t => g.get (Z t) (I t)) := ((FnV.fixed g.coded).call s).look i
theorem setD {Z I L : Γ → N M} (s : Num A Z) (i : Num A I) (l : Num A L) :
    Num A (fun t => g.set (Z t) (I t) (L t)) :=
  (FnV.fixed (index_in g.coded _)).call
    (editD (Num.const _) ((FnV.fixed g.coded).call s) i l)

theorem good (u : s < volume w n) (a : i < n) : g.get s i < w := (g.lists.has u).2 i a

theorem switch (u : s < volume w n) (i : N M) (h : l < w) :
    g.set s i l < volume w n ∧ g.enumer (g.set s i l) = edit n (g.enumer s) i l :=
  g.lists.recovers (edit_box (g.lists.has u) h i)

theorem selected (u : s < volume w n) (a : i < n) (h : l < w) :
    g.get (g.set s i l) i = l := by
  rw [get,(g.switch u i h).2,edit_get a,ite_eq_left rfl]

theorem other (u : s < volume w n) (v : j < n) (e : j ≠ i) (h : l < w) :
    g.get (g.set s i l) j = g.get s j := by
  rw [get,(g.switch u i h).2,edit_get v,ite_eq_right e,get]

theorem undo (u : s < volume w n) (a : i < n) (h : l < w) :
    g.set (g.set s i l) i (g.get s i) = s := by
  have t := g.switch u i h
  have q := g.switch t.1 i (g.good u a)
  apply g.lists.1 _ _ q.1 u
  rw [q.2,t.2,get,edit_back (g.lists.has u)]

end Grid

end Lottery

end Listing
end RR.Internal
