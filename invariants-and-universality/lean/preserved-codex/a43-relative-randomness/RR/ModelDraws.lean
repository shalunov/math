import RR.ModelFace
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

theorem readD {I J : Γ → N M} {Y : Γ → Real M}
    (s : Num A I) (j : Num A J) (y : RV A Y) :
    D A (fun z => g.readsSeeds c b' (I z) (J z) (Y z)) := by
  apply D.and ((c.drawD y).eq j)
  apply D.allN
  let i := Num.norm (V.last A)
  exact (i.lt (Num.const _)).imp ((digitD b' (laneD i.s y.up)).eq (g.getD s.up i))

theorem readR (s j : N M) : Region M (g.readsSeeds c b' s j) :=
  fun y => g.readD c b' (Num.const _) (Num.const _) y

theorem read_exists (y : Real M) :
    ∃ s j, s < volume w n ∧ j < m ∧ g.readsSeeds c b' s j y := by
  let t := fun i => digit b' (lane (S i) y)
  have h : Inside t :=
    graph_exists (digitD b' (laneD (Num.norm (V.root M)).s (RV.const _)))
  have u : Box n w (tab n t) := box_tab h (fun i _ => (digit_get b' _).1)
  obtain ⟨s,l,e⟩ := (g.lists.2 _).mp u
  refine ⟨s,c.draw y,l,(c.get y).1,rfl,fun i v => ?_⟩
  rw [get,e,look_tab h v]

theorem read_unique (u : s < volume w n) (v : t < volume w n)
    (e : g.readsSeeds c b' s j y) (f : g.readsSeeds c b' t k y) : s = t ∧ j = k :=
  ⟨g.lists.1 _ _ u v ((g.lists.has u).eq (g.lists.has v)
    fun i h => (e.2 i h).symm.trans (f.2 i h)),e.1.symm.trans f.1⟩

def blockDepth (c : Coins m) (b' : Coins w) (n : N M) :=
  cp (S n) (plus c.width b'.width)

theorem face_small {i : N M} (h : face c b' n i) : i < blockDepth c b' n := by
  rcases h with ⟨l,h,rfl⟩|⟨i,l,u,h,rfl⟩
  · exact cp_lt (llt (monoL _ (zle _)) (strictR _ (tll h (leP _ _))))
  exact cp_lt (llt (monoL _ (monoS (le_of_lt u))) (strictR _ (tll h (leQ _ _))))

theorem read_local (u : s < volume w n) (v : j < m) (h : blockDepth c b' n ≤ l) :
    Local l (g.readsSeeds c b' s j) := by
  intro x y p e
  apply (g.reads_iff c b' u v _).mpr
  exact fun i r => ((g.reads_iff c b' u v _).mp e i r).trans (p _ (tll (face_small c b' r) h))

def multiplicity (c : Coins m) (b' : Coins w) (n l : N M) :=
  size (Cell (face c b' n) (blank M)) l

theorem read_size (u : s < volume w n) (v : j < m) (l : N M) :
    size (g.readsSeeds c b' s j) l = multiplicity c b' n l := by
  have e := funext fun y => propext (g.reads_iff c b' u v y)
  rw [e]
  exact cell_eq (faceD c b' n) _ _ l

end Grid

end Lottery

end Listing
end RR.Internal
