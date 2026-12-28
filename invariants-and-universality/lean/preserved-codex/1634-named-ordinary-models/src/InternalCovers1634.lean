import ChangedSlices1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {V Y I K L D : ZFSet.{u}}

include B in
theorem cover_catalog (v : Ranked M V) :
    ∃ Y, Ranked M Y ∧ (∀ F ∈ Y, ∀ x y n, pair x n ∈ F → pair y n ∈ F → x = y) ∧
      ∀ A, AtMost M omega A → A ⊆ V → ∃ F ∈ Y, ∀ z ∈ A, ∃ n ∈ omega, pair z n ∈ F := by
  have r := Ranked.mul B v (B.omega_square.rank B.nat (B.idBound B.nat))
  obtain ⟨X,p⟩ := B.space.power r.1
  let Y := ZFSet.sep (fun F => ∀ x ∈ M, ∀ y ∈ M, ∀ n ∈ M, pair x n ∈ F → pair y n ∈ F → x = y) X
  have ym : Y ∈ M := B.sep p.1 (by internal_def)
  refine ⟨Y,Ranked.subset B (Ranked.power B r p) ym (fun _ m => (mem_sep.mp m).1),?_,?_⟩
  · intro F t x y n a b
    obtain ⟨j,k⟩ := mem_sep.mp t
    have s := ((p.2 _).mp j).2
    have u := pair_mem_prod.mp (s a)
    exact k x (B.transitive v.1 u.1) y (B.transitive v.1 (pair_mem_prod.mp (s b)).1) n
      (B.transitive B.nat u.2) a b
  rintro A ⟨_,F,m,e⟩ s
  refine ⟨F,mem_sep.mpr ⟨(p.2 _).mpr ⟨m,?_⟩,fun x _ y _ n _ => e.2 x y n⟩,?_⟩
  · intro z a
    obtain ⟨x,b,n,c,rfl⟩ := mem_prod.mp (e.1.1 a)
    exact pair_mem_prod.mpr ⟨s b,c⟩
  intro z h
  obtain ⟨n,a,_⟩ := e.1.2 z h
  exact ⟨n,(pair_mem_prod.mp (e.1.1 a)).2,a⟩

variable (U : Space M)
include U in
theorem space_pick (im : I ∈ M) (ym : Y ∈ M) (lm : L ∈ M)
    (h : ∀ i ∈ I, ∃ y ∈ Y, pair i y ∈ L)
    (ord : OrdinalSet K) (km : K ∈ M) (b : Below M Y K) :
    ∃ F ∈ M, IsFunc I Y F ∧ F ⊆ L := by
  obtain ⟨e,em,f⟩ := b
  let d := fun i j => ∃ y ∈ Y, pair i y ∈ L ∧ pair y j ∈ e
  let T := relation I K d
  have w := (two lm em).cons ym
  have v := (w.cons km).cons im
  have tm : T ∈ M := relation_mem U im km w (Test.someIn U (parameter v 2).up.up
    ((Test.edge U Slot.new.up.up Slot.new (parameter v 3).up.up.up).and
     (Test.edge U Slot.new Slot.new.up (parameter v 4).up.up.up)))
  let F := relation I Y (fun i y => pair i y ∈ L ∧ ∃ j ∈ K, pair y j ∈ e ∧ ¬ ∃ k ∈ j, pair i k ∈ T)
  have a := ((two lm em).cons tm).cons km
  have t := (a.cons ym).cons im
  have fm : F ∈ M := relation_mem U im ym a
    ((Test.edge U Slot.new.up Slot.new (parameter t 4).up.up).and
      (Test.someIn U (parameter t 2).up.up
       ((Test.edge U Slot.new.up Slot.new (parameter t 5).up.up.up).and
        (Test.someIn U Slot.new (Test.edge U Slot.new.up.up.up Slot.new (parameter t 3).up.up.up.up)).not)))
  refine ⟨F,fm,⟨fun _ u => (mem_sep.mp u).1,?_⟩,?_⟩
  · intro i s
    obtain ⟨y,m,q⟩ := h i s
    obtain ⟨j,l,_⟩ := f.1.2 y m
    obtain ⟨k,⟨u,⟨z,r,p,o⟩,n⟩,uniq⟩ := ord.least (d := d i)
      ⟨j,(pair_mem_prod.mp (f.1.1 l)).2,y,m,q,l⟩
    refine ⟨z,rel_mem.mpr ⟨s,r,p,k,u,o,fun ⟨_,b,c⟩ => n _ b (rel_mem.mp c).2.2⟩,?_⟩
    intro z' e'
    obtain ⟨_,r',p',k',u',o',n'⟩ := rel_mem.mp e'
    obtain rfl := uniq k' ⟨u',⟨z',r',p',o'⟩,fun w b c => n' ⟨w,b,
      rel_mem.mpr ⟨s,ord.1 _ u' _ b,c⟩⟩⟩
    exact f.2 _ _ _ o' o
  intro z hz
  obtain ⟨_,_,_,_,_,rfl,k,_⟩ := mem_sep.mp hz
  exact k

end IU1634.Internal
