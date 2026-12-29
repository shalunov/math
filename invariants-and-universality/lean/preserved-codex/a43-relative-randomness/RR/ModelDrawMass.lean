import RR.ModelCardUnion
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

def cylinders (P : N M → N M → Prop) (y : Real M) :=
  ∃ s j, s < volume w n ∧ j < m ∧ P s j ∧ g.readsSeeds c b' s j y

theorem cylinder_size {P : N M → N M → Prop} (h : blockDepth c b' n ≤ l)
    (a : Card (pile (volume w n) (fun s j => P s j ∧ j < m)) k) :
    size (g.cylinders c b' P) l = times k (multiplicity c b' n l) := by
  let F := fun z : N M => g.readsSeeds c b' (lo z) (hi z)
  let Z := pile (volume w n) (fun s j => P s j ∧ j < m)
  have e : g.cylinders c b' P = meeting Z F := by
    funext y
    apply propext
    constructor
    · rintro ⟨s,j,r,d,t,u⟩
      exact ⟨cp s j,⟨s,j,r,⟨t,d⟩,rfl⟩,by simpa only [F,lo_cp,hi_cp] using u⟩
    rintro ⟨_,⟨s,j,r,⟨t,d⟩,rfl⟩,u⟩
    exact ⟨s,j,r,d,t,by simpa only [F,lo_cp,hi_cp] using u⟩
  rw [e]
  apply meet_card (F:=F) (fun z y => g.readD c b' z.lo z.hi y) a
  · rintro _ ⟨s,j,u,⟨_,v⟩,rfl⟩
    simpa only [F,lo_cp,hi_cp] using g.read_local c b' u v h
  · rintro x _ _ ⟨s,j,u,_,rfl⟩ ⟨t,i,v,_,rfl⟩ r q
    simp only [F,lo_cp,hi_cp] at r q
    obtain ⟨rfl,rfl⟩ := g.read_unique c b' u v r q
    rfl
  rintro _ ⟨s,j,u,⟨_,v⟩,rfl⟩
  simpa only [F,lo_cp,hi_cp] using g.read_size c b' u v l

theorem cylinder_total (h : blockDepth c b' n ≤ l) :
    pow l = times (times (volume w n) m) (multiplicity c b' n l) := by
  obtain ⟨g⟩ := has_grid n w
  have a : Card (pile (volume w n) (fun _ j => True ∧ j < m))
      (times (volume w n) m) :=
    copies_card (fun j => ((j.lt (Num.const m)).congr (by intro a; simp only [true_and])))
      (by simpa only [true_and] using segment_card m) _
  have e : slice (g.cylinders c b' (fun _ _ => True)) l = Level l := by
    funext z
    apply propext
    constructor
    · exact fun ⟨y,q,_⟩ => ⟨y,q⟩
    rintro ⟨y,rfl⟩
    obtain ⟨s,j,r,t,d⟩ := g.read_exists c b' y
    exact ⟨y,rfl,s,j,r,t,trivial,d⟩
  rw [← g.cylinder_size c b' (P:=fun _ _ => True) h a,size,e,(level_count l).value]

end Grid

end Lottery

end Listing
end RR.Internal
