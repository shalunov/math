import RR.ModelCubeAgreement
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

open OpenMass
variable {U W : Real M}

def coordIndex (s : N M) := S (ev (cp s (only 0)))
def Bureau (g : Fn M) (W : Real M) :=
  ∀ s i, Scheme W (cp s i) g (coordIndex s)

theorem bureau (v : Inside g) : ∃ W, Bureau g W := by
  let P := fun i w => number (lo w) w < lo (g (cp (coordIndex (lo i)) (lo w)))
  have a := Num.norm (V.root M)
  have t := a.lo.lo.cp (Num.const (only 0))
  obtain ⟨W,r⟩ := mark_set P ((rankD (sampleD a.hi) a.hi.lo).lt
    ((FnV.fixed v).call ((t.add t).s.cp a.hi.lo)).lo)
  exact ⟨W,fun s i w => by rw [r];simp only [P,lo_cp]⟩

theorem same_row (b : Bureau g W) (s i j : N M) (X : Real M) :
    OpenAt W (cp s i) X ↔ OpenAt W (cp s j) X := by
  apply exists_congr;intro w;rw [b s i w,b s j w]

theorem catalog_row (b : Bureau g W) (q : Catalog W U) (r : 0 < lo w)
    (s : N M) (X : Real M) : OpenAt W (cp s 0) X ↔ OpenAt U (cp s w) X := by
  rw [q]
  constructor
  · intro t i _
    exact (draw_spec _ _ _ _).mpr ((same_row b _ _ _ _).mp t)
  intro v
  exact (same_row b _ _ _ _).mpr ((draw_spec _ _ _ _).mp (v 0 r))

theorem full_edge (q : Catalog W U) (r : lo w = 0) (s n : N M) :
    pow n ≤ S (Chart.edge U (cp s w) n) := by
  have h (x : Real M) : OpenAt U (cp s w) x := by
    rw [q]
    exact fun _ t => (lt0 _ (by rwa [r] at t)).elim
  obtain ⟨D,t⟩ := mark_set (M:=M) (fun _ _ => (0:N M) = 0)
    ((Num.const _).eq (Num.const _))
  have f : Hit D 0 0 = Level 0 := by
    funext y
    apply propext
    refine ⟨hit_level,?_⟩
    rintro ⟨x,rfl⟩
    exact ⟨_,rfl,Cyl x 0,by rw [Cyl,lo_tab];exact refl _,(t _ _).mpr rfl,own _ _⟩
  have y := OpenMass.mono (U:=D) (u:=0) (fun x _ => h x) (edge_ceiling U (cp s w) n) 0
  rw [charge,f,Card.value (level_count _),pow,stretch_zero,stretch_zero] at y
  exact y

theorem value_equal (s : FixedPoint f g)
    (h : ∀ n z, value f n z a = value f n z b) : CrossLe g a g b := by
  intro p q
  obtain ⟨n,z,u,v,_⟩ := joint_block s a b a p q p
  rw [h] at u
  apply cancel_stretch (n:=depth n)
  rw [stretch_swap,stretch_swap _ p]
  apply ll (stretch_mono _ u.1)
  rw [stretch_swap]
  exact stretch_mono _ v.2

theorem value_const (v : ∀ n x, stageMap f n (cp x a) = stretch b n) (n z : N M) :
    value f n z a = stretch b (depth n) := by
  simp only [value,v]
  change times (stretch b n) (pow (stepSize n)) = _
  rw [times_comm,times_pow,depth,stretch_assoc]

theorem point_const (s : FixedPoint f g)
    (v : ∀ n x, stageMap f n (cp x a) = stretch b n) (p : N M) :
    lo (g (cp a p)) ≤ stretch b p ∧ stretch b p ≤ hi (g (cp a p)) := by
  obtain ⟨n,z,h,_⟩ := joint_block s a a a p p p
  rw [value_const v,Enclosed,stretch_swap b] at h
  exact ⟨cancel_stretch h.1,cancel_stretch h.2⟩

theorem odd_alias (b : Real M) (o : Op M) (r : lo w ≠ 0) (s n z : N M) :
    value (lawMap b o) n z (S (ev (cp s w))) = value (lawMap b o) n z (coordIndex s) := by
  simp only [value,stageMap,lawMap,coordIndex,only,lo_tab,lo_cp,hi_cp,div_odd,
    ite_eq_right nz,ite_eq_right r]

end RR.Internal.Cubical
