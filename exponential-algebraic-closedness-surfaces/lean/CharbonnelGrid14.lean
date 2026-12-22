module
public import CharbonnelThin14
public import PfaffCompactLimits14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Grid
open EAC.ResultI.Count.HP.Uniform Uniform.Generic14
variable {d:ℕ} {S:Type}
abbrev Box (l u:Space d) : Set (Space d) := {x|∀ j,x j∈Icc (l j) (u j)}
def pins (l u x:Space d):Finset (Fin d) := by classical exact Finset.univ.filter (fun j=>x j=l j ∨ x j=u j)
@[simp] theorem mem_pins {l u x:Space d} {j:Fin d}: j∈pins l u x ↔ x j=l j ∨ x j=u j :=by classical simp [pins]
def bottom (l x:Space d) : Finset (Fin d) := by classical exact Finset.univ.filter (fun j=>x j=l j)
def top (u x:Space d) : Finset (Fin d) := by classical exact Finset.univ.filter (fun j=>x j=u j)
@[simp] theorem mem_bottom {l x:Space d} {j:Fin d}: j∈bottom l x ↔ x j=l j :=by classical simp [bottom]
@[simp] theorem mem_top {u x:Space d} {j:Fin d}: j∈top u x ↔ x j=u j :=by classical simp [top]

/-- Ignore one coordinate, and cut every other coordinate by its closed interval
or by either endpoint according to the two masks. -/
def face (i:Fin d) (L R:Finset (Fin d)) (l u:Space d) : Set (Space d) :=
 {z|∀j,j≠i→z j∈Icc (l j) (u j) ∧ (j∈L→z j=l j) ∧ (j∈R→z j=u j)}

theorem face_budget {B:S→Set (Space d)} (H:CutPieces B) :
 ∃K,∀s i L R l u,PieceCover K (B s ∩ face i L R l u) := by
 classical
 let F (q:(Fin 5×Fin d)→ℝ):Set (Space d):={z|∀j,q (0,j)≠0→z j∈Icc (q (1,j)) (q (2,j)) ∧
                  (q (3,j)≠0→z j=q (1,j)) ∧ (q (4,j)≠0→z j=q (2,j))}
 have fmt:Format false F:=by
   apply format_of;intro α U q z hq hz
   apply Form.all;intro j
   exact Uniform.imp (Uniform.eq (hq (0,j)) (Uniform.c 0)).neg
      ((((Uniform.lt (hz j) (hq (1,j))).neg.congr fun _=>not_lt).conj ((Uniform.lt (hq (2,j)) (hz j)).neg.congr fun _=>not_lt)).conj
      ((Uniform.imp (Uniform.eq (hq (3,j)) (Uniform.c 0)).neg (Uniform.eq (hz j) (hq (1,j)))).conj
       (Uniform.imp (Uniform.eq (hq (4,j)) (Uniform.c 0)).neg (Uniform.eq (hz j) (hq (2,j))))))
 obtain ⟨K,cap⟩:=H fmt
 refine ⟨K,fun s i L R l u=>?_⟩
 let q (p:Fin 5×Fin d):ℝ:= ![if p.2=i then 0 else 1,l p.2,u p.2,if p.2∈L then 1 else 0,if p.2∈R then 1 else 0] p.1
 have e:F q=face i L R l u:=by ext z;simp [F,face,q]
 rw [←e];apply cap

/-- Each hit cube avoiding all its vertices admits a slice which meets the
cube but can never meet either endpoint in one distinguished coordinate.
This uses a maximum over finitely many attained face dimensions, not
compactness or path connectivity of the set being sampled. -/
theorem escape_face {A:Set (Space d)} {l u:Space d} (hit:(A∩Box l u).Nonempty)
 (avoid:∀x∈A,¬∀j,x j=l j ∨ x j=u j) :
 ∃(i:Fin d) (L R:Finset (Fin d)),
  (∃x∈A∩face i L R l u,x i∈Icc (l i) (u i)) ∧
  ∀x∈A∩face i L R l u,x i∈Icc (l i) (u i)→x i∈Ioo (l i) (u i) := by
 classical
 let V:=Finset.univ.filter (fun v:Finset (Fin d)=>∃x∈A∩Box l u,pins l u x=v)
 obtain ⟨w,hw⟩:=hit
 have ne:V.Nonempty:=⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,rfl⟩⟩
 obtain ⟨v,hv,maximal⟩:=Finset.exists_max_image V Finset.card ne
 obtain ⟨z,hz,hv'⟩:= (Finset.mem_filter.mp hv).2
 obtain ⟨i,hi⟩:=not_forall.mp (avoid z hz.1)
 refine ⟨i,bottom l z,top u z,⟨z,⟨hz.1,fun j _=>⟨hz.2 j,fun h=>mem_bottom.mp h,fun h=>mem_top.mp h⟩⟩,hz.2 i⟩,?_⟩
 intro x hx xi
 have box:x∈Box l u:=by intro j;by_cases e:j=i;simpa [e] using xi;exact (hx.2 j e).1
 have sub:pins l u z ⊆ pins l u x:=by
    intro j h;have nj:j≠i:=by intro e;subst j;exact hi (mem_pins.mp h)
    rcases mem_pins.mp h with h|h
    · exact mem_pins.mpr (Or.inl ((hx.2 j nj).2.1 (mem_bottom.mpr h)))
    · exact mem_pins.mpr (Or.inr ((hx.2 j nj).2.2 (mem_top.mpr h)))
 have bo:(pins l u x).card≤(pins l u z).card:=by
    rw [hv'];apply maximal;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,⟨hx.1,box⟩,rfl⟩
 have eq:=Finset.eq_of_subset_of_card_le sub bo
 have notpin:¬ (x i=l i ∨ x i=u i):=by
    intro pin;exact hi (mem_pins.mp (eq.symm ▸ mem_pins.mpr pin))
 exact ⟨lt_of_le_of_ne xi.1 (fun e=>notpin (Or.inl e.symm)),lt_of_le_of_ne xi.2 (fun e=>notpin (Or.inr e))⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Grid
end
