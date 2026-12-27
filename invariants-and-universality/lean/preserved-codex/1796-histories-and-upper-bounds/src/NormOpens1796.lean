import RealLists1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G : GroupCode M) {Q R f d t b : M.obj}

def NormOpen (d U : M.obj) :=
  M.sub U G.carrier ∧ ∀ x, M.mem x U → ∃ r : Radius M,
    ∀ y, M.mem y G.carrier → M.mem (frac r) (M.app d (difference G x y)) → M.mem y U

def NormTopology (d t : M.obj) := ∀ U, M.mem U t ↔ NormOpen G d U

theorem local_at (n : CutNorm G Q R f d) (a : Abelian G) (p : Definite G Q d) :
    ∃ t b, LocalNorm G Q R f d t b := by
  obtain ⟨w,h⟩ := cut_distance G n
  obtain ⟨C,r⟩ := M.relate G.carrier G.carrier (M.env d)
    (fun s => s 0 = s 1) (by sets16410)
  obtain ⟨i,m,e⟩ := ZFCModel.select r (fun x hx => ⟨x,hx,rfl⟩)
  have j (x) (hx : M.mem x G.carrier) : M.app i x = x := (e _ hx).symm
  have k : Separation G G w i := by
    refine ⟨⟨fun _ hx => hx,m,j,?_,?_⟩,⟨m,j _ G.unit_mem,?_⟩,?_⟩
    · intro x hx
      rw [j _ hx]
      exact (h.pre G n a).diag _ hx
    · intro x y hx hy
      rw [j _ hx,j _ hy]
      exact ⟨fun l => l ▸ (h.pre G n a).diag _ hx,
        fun l => definite_delta G p hx hy ((h.near G n hx hy).mp l)⟩
    · intro x y hx hy
      rw [j _ (product_mem G hx hy),j _ hx,j _ hy]
    intro x hx
    rw [j _ (inverse_mem G hx),j _ hx]
  exact local_norm G n h k n (fun _ hx => by rw [j _ hx]) a

theorem LocalNorm.basis (g : LocalNorm G Q R f d t b) {U x}
    (u : M.mem U t) (v : M.mem x U) :
    ∃ r : Radius M, ∀ y, M.mem y G.carrier →
      M.mem (frac r) (M.app d (difference G x y)) → M.mem y U := by
  obtain ⟨_,k,c,w⟩ := g
  have h := k.top.subsets _ u _ v
  obtain ⟨r,l⟩ := k.basis _ h _ u v
  rcases radius_le_total r c with e|e
  · exact ⟨r,fun y hy z => l _ hy ((w _ _ h hy r e).mpr z)⟩
  exact ⟨c,fun y hy z => l _ hy (k.upper _ _ h hy _ _ e ((w _ _ h hy c (radius_self _)).mpr z))⟩

end IU1796.History
