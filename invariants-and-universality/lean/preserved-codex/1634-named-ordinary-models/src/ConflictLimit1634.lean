import ConflictHull1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a X Y L N F Z : ZFSet.{u}}
  (v : StepBound M omega a) (h : Conflicting M X Y L N)

include B v h in
theorem all_selected (f : Avoider M X Y L F)
    (zm : Z ∈ M) (d : Expands M X Y F L Z a) :
    Y ⊆ Panel M Y F (PastRows M X Z a) := by
  intro y u
  have pm := B.past h.literals zm v.mem
  have nm := h.negative
  have ym := B.transitive h.labels.1 u
  let S := ZFSet.sep (fun x => pair y x ∈ N) (PastRows M X Z a)
  have sm : S ∈ M := B.sep pm (by internal_def)
  have sub : S ⊆ PastRows M X Z a := fun _ e => (mem_sep.mp e).1
  have sx : S ⊆ X := fun _ e => (mem_sep.mp (sub e)).1
  obtain ⟨A,m,_,k,cover⟩ := h.negWidth y u
  have b := B.compose sm B.nat (B.below_sub sm m
    (fun x e => cover x (sx e) (mem_sep.mp e).2)) k
  obtain ⟨i,j,s⟩ := v.bounded B h.literals zm sm b sub
  obtain ⟨z,e⟩ := f.full S sm sx y u
    (fun x _ t c => h.disjoint y u x (sx t) c (mem_sep.mp t).2)
  obtain ⟨g,gm,r⟩ := b
  have w : Width M S omega := ⟨g,gm,B.coding B.nat r⟩
  obtain ⟨q,p⟩ := f.good _ _ e
  have eq : y = z := by
    by_contra ne
    obtain ⟨x,t,n,l⟩ := h.meet y u z q ne
    have y' : z ∈ Panel M Y F (PastRows M X Z i) :=
      mem_sep.mpr ⟨q,S,sm,e,w,fun _ _ a => s a⟩
    have hit := (d i j x t).mpr ⟨z,y',l⟩
    have xs : x ∈ S := mem_sep.mpr ⟨mem_sep.mpr
      ⟨t,i,B.transitive v.mem j,j,hit⟩,n⟩
    exact p x (B.transitive h.literals t) xs l
  subst z
  exact mem_sep.mpr ⟨u,S,sm,e,w,fun _ _ a => sub a⟩

include B v h in
theorem Conflicting.bound (rank : Ranked M (prod X a)) : Below M Y a := by
  obtain ⟨F,f⟩ := h.pick B
  obtain ⟨Z,m,d⟩ := expansion B v h f
  have k := expansion_bound B v h f rank m d
  obtain ⟨u,b⟩ := f.panel B v h.labels.1 (B.past h.literals m v.mem) k
  exact B.compose h.labels.1 v.mem
    (B.below_sub h.labels.1 u (all_selected B v h f m d)) b

end IU1634.Internal
