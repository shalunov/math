import ChartNative874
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
include z

theorem code_sequence : sequenceIn g D ↔ IU.SmallTests.MapTo g B.omega D := by
  rw [sm_map z,← code_graph z]
  exact ⟨by rintro ⟨w,h,v⟩; obtain rfl := omega_iff.mp h; exact v,
    fun h => ⟨_,native_omega _,h⟩⟩

omit z in
theorem code_union : unionOf g X ↔ IU.SmallTests.SeqUnion X g B.omega := by
  apply forall_congr'
  intro r
  apply iff_congr Iff.rfl
  exact exists_congr fun i => exists_congr fun y =>
    and_congr nat_iff (and_congr sm_app Iff.rfl)

theorem sigma_join (q : cylinderSigma D) (p : B.mem X D) (w : B.mem Y D)
    (e : IU.SmallTests.JoinSet U X Y) : B.mem U D := by
  let f := fun i => if i = B.empty then X else Y
  have v : V (base B) f := V.ite ((V.root B).eq (V.const _)) (V.const _) (V.const _)
  have d (i) (_ : B.mem i B.omega) : B.mem (f i) D := by unfold f; split <;> assumption
  obtain ⟨m,g⟩ := table z B.omega D v d
  obtain ⟨T,k,h⟩ := q.2.2.2 _ ((code_sequence z).mpr ((sm_map z).mpr m))
  have u := code_union.mp h
  have b : T = U := by
    apply B.ext
    intro x
    refine (u x).trans (Iff.trans ?_ (e x).symm)
    constructor
    · rintro ⟨i,a,t,r,b⟩
      have j : a = f i := (z.app_eq m (sm_get.mp r)).symm.trans (g i t)
      rw [j] at b
      unfold f at b
      split at b
      · exact .inl b
      · exact .inr b
    · have r (i) (t : B.mem i B.omega) : IU.SmallTests.Get (InternalGraph B B.omega f) i (f i) :=
        sm_get.mpr (by rw [← g i t]; exact (m.2 i t).2)
      rintro (a|a)
      · exact ⟨_,_,z.infinity.1.1,r _ z.infinity.1.1,by simpa only [f,ite_true] using a⟩
      · exact ⟨_,_,(1 : N B).ok,r _ (1 : N B).ok,by
          change B.mem x (if B.succ B.empty = B.empty then X else Y)
          simp only [z.succ_ne,ite_false]
          exact a⟩
  exact b ▸ k

theorem sigma_contains (hc : maps B.toSets B.omega B.two C) (q : cylinderSigma D)
    (u : IU.SmallTests.Word s B.omega) (v' : IU.SmallTests.Cylinder v s C) : B.mem v D := by
  obtain ⟨b,n,a,j,p⟩ := u
  have m := read_word z (s:=s) ⟨b,n,a,j,p⟩ p.1
  obtain ⟨r,r',h⟩ := IU.SmallTests.BM.pad (sm_zf z) ((sm_map z).mpr m)
    (z.omega_trans _ j) (show B.mem B.empty B.two from (z.succ_mem _ _).mpr (.inl z.one_mem))
  have g := (sm_map z).mp r'
  obtain ⟨A,t,l⟩ := q.2.1 r n ((codes_binary z hc).mpr ((hc _).mpr g)) (nat_iff.mpr j)
  have c := (word_cyl (n:=⟨n,j⟩) z hc m g h).mp l
  exact (B.ext A v (fun x => (c x).trans (v' x).symm)) ▸ t

#print axioms code_sequence
#print axioms code_union
#print axioms sigma_join
#print axioms sigma_contains
end IU874.Link
