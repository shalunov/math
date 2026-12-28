import InternalCovers1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {V Y a K D L : ZFSet.{u}}

include U in
theorem column_choice (vm : V ∈ M) (am : a ∈ M) (wm : omega ∈ M)
    (dm : D ∈ M) (ym : Y ∈ M) (km : K ∈ M) (o : OrdinalSet K) (k : Below M Y K)
    (h : ∀ i ∈ a, ∃ F ∈ Y, ∀ z ∈ V, pair i z ∈ D → ∃ n ∈ omega, pair z n ∈ F) :
    ∃ L ∈ M, IsFunc a Y L ∧ ∀ i F, pair i F ∈ L → ∀ z ∈ V, pair i z ∈ D →
      ∃ n ∈ omega, pair z n ∈ F := by
  let T := relation a Y (fun i F => ∀ z ∈ V, pair i z ∈ D → ∃ n ∈ omega, pair z n ∈ F)
  have w := (two vm wm).cons dm
  have t := (w.cons ym).cons am
  have tm : T ∈ M := relation_mem U am ym w (Test.every U (parameter t 3).up.up
    ((Test.edge U Slot.new.up.up Slot.new (parameter t 2).up.up.up).imp
      (Test.someIn U (parameter t 4).up.up.up
        (Test.edge U Slot.new.up Slot.new Slot.new.up.up))))
  obtain ⟨L,lm,f,r⟩ := space_pick U am ym tm (by
    intro i s
    obtain ⟨F,e,b⟩ := h i s
    exact ⟨F,e,rel_mem.mpr ⟨s,e,b⟩⟩) o km k
  exact ⟨L,lm,f,fun _ _ x => (rel_mem.mp (r x)).2.2⟩

include U in
theorem column_index (vm : V ∈ M) (am : a ∈ M) (wm : omega ∈ M)
    (dm : D ∈ M) (ym : Y ∈ M) (lm : L ∈ M) (f : IsFunc a Y L)
    (u : ∀ F ∈ Y, ∀ x y n, pair x n ∈ F → pair y n ∈ F → x = y)
    (e : ∀ i F, pair i F ∈ L → ∀ z ∈ V, pair i z ∈ D → ∃ n ∈ omega, pair z n ∈ F)
    (o : OrdinalSet a) (s : Below M (prod a omega) a) :
    ∃ A ∈ M, Below M A a ∧ ∀ i ∈ a, ∀ z ∈ V, pair i z ∈ D → z ∈ A := by
  let A := ZFSet.sep (fun z => ∃ i ∈ a, pair i z ∈ D) V
  have v := two am dm
  have m : A ∈ M := coded U vm v (Test.someIn U (parameter v 0)
    (Test.edge U Slot.new input.up (parameter v 1).up))
  have p := U.prod am wm
  let T := relation A (prod a omega) (fun z x => ∃ i ∈ a, ∃ n ∈ omega, x = pair i n ∧
    ∃ F ∈ Y, pair i F ∈ L ∧ pair z n ∈ F)
  have w := ((two ym lm).cons wm).cons am
  have t := (w.cons p).cons m
  have tm : T ∈ M := relation_mem U m p w (Test.someIn U (parameter t 2).up.up
    (Test.someIn U (parameter t 3).up.up.up
      ((Test.pairIs U Slot.new.up Slot.new Slot.new.up.up).and
        (Test.someIn U (parameter t 4).up.up.up.up
          ((Test.edge U Slot.new.up.up Slot.new (parameter t 5).up.up.up.up.up).and
            (Test.edge U Slot.new.up.up.up.up Slot.new.up Slot.new))))))
  refine ⟨A,m,least_index U m p am o s tm ?_ ?_,fun _ i _ z j => mem_sep.mpr ⟨z,_,i,j⟩⟩
  · intro z b
    obtain ⟨x,i,l,r⟩ := mem_sep.mp b
    obtain ⟨F,g,_⟩ := f.2 _ l
    obtain ⟨n,j,k⟩ := e _ _ g _ x r
    have a := pair_mem_prod.mpr ⟨l,j⟩
    exact ⟨_,a,rel_mem.mpr ⟨b,a,i,l,n,j,rfl,F,(pair_mem_prod.mp (f.1 g)).2,g,k⟩⟩
  intro z z' y j k
  obtain ⟨_,_,_,_,_,_,rfl,F,r,g,b⟩ := rel_mem.mp j
  obtain ⟨_,_,_,_,_,_,eq,_,_,g',b'⟩ := rel_mem.mp k
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  exact u F r _ _ _ b (func_single f g' g ▸ b')

end IU1634.Internal
