import InitialRanks1794

/-! Turn two internal partial covers into a genuine ground bijection with an initial ordinal. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

theorem Ground.enumerate (d : Ground V) (hk : K ∈ V) (o : OrdinalDomain K)
    (init : SetInitial V K) (hd : D ∈ V) (upper : SetAtMost V D K)
    (lower : SetAtMost V K D) : SetBijection V K D := by
  obtain ⟨E,he,one,sur⟩ := upper
  have fm : Formula V (fun x => ∃ y ∈ D, First E x y) := by unfold First; ground_formula
  obtain ⟨Y,hy,w⟩ := d.sep hk _ fm
  have sub : Y ⊆ K := PSet.subset_iff.mpr fun _ h => ((w _).mp h).1
  have inc := PSet.subset_iff.mp sub
  have all (y) (h : y ∈ D) : ∃ x ∈ Y, First E x y := by
    obtain ⟨_,hx,t⟩ := o.first (sur _ h)
    exact ⟨_,(w _).mpr ⟨hx,_,h,t⟩,t⟩
  have le : SetAtMost V D Y := ⟨_,he,fun _ hx => one _ (inc hx),fun y h => by
    obtain ⟨_,hx,t⟩ := all _ h
    exact ⟨_,hx,t.1⟩⟩
  obtain ⟨F,hf,u,v,r,q⟩ := d.initial_ranks hk o init hy sub (d.compose hk hd hy lower le)
  let g (i y : Obj.{u}) := ∃ x ∈ Y, pairSet x i ∈ F ∧ First E x y
  have test : Binary V g := by unfold Binary g First; ground_formula
  have ext : Compatible g := by
    intro x y z a ex ey t
    simpa only [g,First,PSet.Mem.congr_left (pairSet_congr (.refl _) ex),
      PSet.Mem.congr_left (pairSet_congr (.refl _) ey)] using t
  obtain ⟨G,hg,b,m⟩ := d.relation hk hd g test ext
  refine ⟨_,hg,⟨b,fun i hi => ⟨?_,?_⟩⟩,?_,?_⟩
  · obtain ⟨_,hx,t⟩ := r _ hi
    obtain ⟨_,_,hy',a⟩ := (w _).mp hx
    exact ⟨_,hy',(m _ hi _ hy').mpr ⟨_,hx,t,a⟩⟩
  · intro a ha b hb l l'
    obtain ⟨_,hx,t,h⟩ := (m _ hi _ ha).mp l
    obtain ⟨_,hz,t',h'⟩ := (m _ hi _ hb).mp l'
    exact one _ (inc hz) _ ha _ hb
      ((PSet.Mem.congr_left (pairSet_congr (q _ hi _ hx _ hz t t') (.refl _))).mp h.1) h'.1
  · intro y h
    obtain ⟨_,hx,t⟩ := all _ h
    obtain ⟨_,hi,a⟩ := v _ hx
    exact ⟨_,hi,(m _ hi _ h).mpr ⟨_,hx,a,t⟩⟩
  · intro y h i hi j hj l l'
    obtain ⟨_,hx,t,f⟩ := (m _ hi _ h).mp l
    obtain ⟨_,hz,t',f'⟩ := (m _ hj _ h).mp l'
    exact u _ hz _ hi _ hj ((PSet.Mem.congr_left
      (pairSet_congr (o.unique (inc hx) (inc hz) f f') (.refl _))).mp t) t'

end IU1794.Extension.Internal.Ordinary.Total
end
