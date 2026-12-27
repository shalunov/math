import ChartWeight874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open IU862.Native.Arithmetic IU862.Native.Iteration IU882
variable {k i j m : N B}

variable {I X Y U T R C Z F W H L e x y g : B.obj}
variable (z : ZF B.toSets)

variable {E D P K O a μ : B.obj}
open IU862.Native.Bridge IU822Internal.DiagProb
open IU.SmallTests.DMeasure
variable {s v r : B.obj}


open IU892Transfer (native)
local notation "RZ" => native (sm_zf z) (sm_omega z)
open IU862.Native.Iteration.Raw
open IU821FO (Cyl stretch pow)
open IU892Transfer (bits)
variable {b t : B.obj}


include z
theorem ord_stretch (a n : N B) :
    ordN z (stretch a n) = stretch (ordN z a) (ordN z n) := by
  apply rec_agree z (f:=stretch a) (g:=stretch (ordN z a))
    (graph_exists (IU821FO.stretchD (Num.const a) (Num.norm (V.root _))))
    (graph_exists (IU821FO.stretchD (Num.const _) (Num.norm (V.root _)))) _ _ n
  · rw [IU821FO.stretch_zero,IU821FO.stretch_zero]
  · intro i h
    rw [IU821FO.stretch_s,IU821FO.stretch_s,ord_plus,h]

theorem ord_pow (n : N B) : ordN z (pow n) = pow (ordN z n) := by
  rw [pow,pow,ord_stretch,ord_one]

theorem word_weight (hc : maps B.toSets B.omega B.two C) (f : NativeFair B μ)
    (p : B.Map s n.v B.two) (t : IU.SmallTests.Cylinder v s C) :
    read B μ (pull B v) = wt n 1 := by
  obtain ⟨b,g,h⟩ := native_word_mass z hc f p t
  obtain ⟨m,rfl⟩ := read_coin g
  have a := f.1.1.2 _ ((translated_spec _).mp m).2
  rw [wt_pos (i:=1) n (next 0)]
  apply numerical_cut_ext a (rationalCut_mem _)
  intro q
  rw [← marked_pos a q,← cut_app,h.2.2 _ _ (cut_fraction _ _ q.den_pos),cut_ratio,rationalCut_has]
  rfl

theorem region_mem (hc : maps B.toSets B.omega B.two C)
    (P : N RZ → Prop) (j : N RZ)
    (e : IU892Transfer.Region C (fun x => P (Cyl (bits (sm_zf z) (sm_omega z) x) j)) v) :
    B.mem v (translatedFamily B) := by
  apply (family_literal z hc v).mpr
  have c : IU.SmallTests.PowerOf C B.omega B.two := fun t => (hc t).trans (sm_map z).symm
  refine IU.SmallTests.DMeasure.Level.borel (sm_zf z) (sm_omega z) (sm_two z) c j.ok
    ⟨fun x m => ((e x).mp m).1,?_⟩
  intro s hs x y hx hy a b
  obtain ⟨m,q⟩ := (e x).mp hx
  have r := IU821FO.cyl_eq (IU892Transfer.sub_agree (sm_zf z) (sm_omega z)
    ((c x).mp m) ((c y).mp hy) (sm_two z) j hs a b)
  exact (e y).mpr ⟨hy,Eq.mp (congrArg P r) q⟩

theorem singleton_weight (hc : maps B.toSets B.omega B.two C) (f : NativeFair B μ)
    (j : N B) {u : N RZ} (g : IU821FO.Level (ordN z j) u) :
    ∃ A, IU892Transfer.Region C
      (fun x => Cyl (bits (sm_zf z) (sm_omega z) x) (ordN z j) = u) A ∧
      read B μ (pull B A) = wt j 1 := by
  obtain ⟨r,rfl⟩ := g
  obtain ⟨m,e⟩ := IU892Transfer.tape_graph (sm_zf z) (sm_omega z) (sm_two z) r
  obtain ⟨s,p,t⟩ := IU.SmallTests.BM.restrict_script (sm_zf z) m (z.omega_trans _ j.ok)
  obtain ⟨A,a⟩ := (sm_zf z).cylinder C s
  have c : IU.SmallTests.PowerOf C B.omega B.two := fun y => (hc y).trans (sm_map z).symm
  obtain ⟨b,_,q⟩ := IU892Transfer.cylinder_word (sm_zf z) (sm_omega z) (sm_two z) c (ordN z j) p
  have w := (q _ ((c _).mpr m)).mp t
  rw [e] at w
  subst b
  exact ⟨A,fun x => (a x).trans (and_congr_right (q x)),word_weight z hc f ((sm_map z).mp p) a⟩

#print axioms ord_stretch
#print axioms ord_pow
#print axioms word_weight
#print axioms singleton_weight
end IU874.Link
