import RevealResult
/-! Original unmarked real fibres, canonical digits and the zero cutoff. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IURevealed
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4200000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {x y z : Γ → Real M} {f g : Γ → M.obj}
variable {P G B : M.obj} {C : Real M} {m d r : N M}

theorem legitimate_words (r d : N M) (x : Real M) (n : N M) :
    Level (depth r d n) (priorWord r d x n) ∧ Level d (block r d x n) := by
  let f := fun j => bit x (plus (depth r d n) j)
  have v : Inside f := graph_exists (bitD (RV.const x)
    ((Num.const _).add (Num.norm (V.root M))))
  have t : bit (tape f) = f := by
    funext j; rw [v.bit_tape];exact bit_bool _ _
  refine ⟨⟨x,rfl⟩,tape f,?_⟩
  rw [Cyl,t];rfl

theorem zero_cutoff_read {I R W : M.obj} (t : Tables G B P r d I R W) (g : Borel G C)
    {x y : Real M} {i : N M} (l : OnCore B x i) (v : Rel G x y)
    (e : ∀ n, Correct P r d x y i n) :
    read M I (mark x i) = (cp i (cp 0 (Cyl x r))).v := by
  have q : Tail P r d x y i 0 := fun n _ => e n
  rw [t.1.lookup l,indexValue,obs_eq g v,encode,no_mistakes q,priorWord,depth_zero]

theorem real_event {U : M.obj} (h : RealBorel M U) : Event M (fun x => M.mem x.v U) := by
  have d : Test M (fun x => M.mem x.v U) := fun v => v.v.mem (V.const U)
  have e : cell (M:=M) (fun x => M.mem x.v U) = U := by
    apply M.ext
    intro w
    rw [cell_spec d]
    by_cases l : M.mem w (M.power M.omega)
    · let x : Real M := ⟨w,(M.power_spec _ _).mp l⟩
      have q : (view M w).v = w := congrArg Real.v (view_eq x)
      rw [and_iff_right l,q]
    exact iff_of_false (fun v => l v.1) (fun v => l (h.1 _ v))
  exact ⟨d,by rw [e];exact h⟩

def RealInjection (G U I : M.obj) (y : Real M) (J : M.obj) :=
  (∀ t, M.mem t J ↔ ∃ x : Real M, M.mem x.v U ∧ Rel G x y ∧
    t = M.ordered x.v (read M I x.v)) ∧
  (∀ x : Real M, M.mem x.v U → Rel G x y → M.mem (read M J x.v) M.omega ∧
    read M J x.v = read M I x.v) ∧
  ∀ x z : Real M, M.mem x.v U → M.mem z.v U → Rel G x y → Rel G z y →
    read M J x.v = read M J z.v → x = z

theorem unmarked_revealed_tail {U : M.obj} (hd : 0 < d) (g : Borel G C)
    (b : RealBorel M U) (p : Predictor P 1 r d)
    (h : ∀ x y : Real M, M.mem x.v U → Rel G x y → Eventually P r d x y 0) :
    ∃ I, (∀ t, M.mem t I ↔ ∃ x : Real M, M.mem x.v U ∧
      t = M.ordered x.v (indexValue G P r d x 0)) ∧
      (∀ x y : Real M, M.mem x.v U → Rel G x y →
        read M I x.v = (encode P r d x y 0).v ∧
        recover P d y (asN M (read M I x.v)) = x) ∧
      ∀ y, ∃ J, RealInjection G U I y J := by
  let f := fun w => indexValue G P r d (view M w) 0
  have v : V (base M) f := by
    let x := RV.view (V.root M)
    exact (encodeD _ _ _ x (obsV G x) (Num.const 0)).v
  obtain ⟨I,t⟩ := IU823FO.replace U ((V.root M).ord v)
  have q (x : Real M) (l : M.mem x.v U) :
      read M I x.v = indexValue G P r d x 0 := by
    apply pick_spec (p:=M.atPair I x.v)
    · exact (t _).mpr ⟨_,l,by unfold f;rw [view_eq]⟩
    intro w u
    obtain ⟨z,_,e⟩ := (t _).mp u
    obtain ⟨rfl,a⟩ := op_inj (M:=M) e
    simpa only [f,view_eq] using a
  refine ⟨I,?_,?_,?_⟩
  · intro w
    rw [t]
    constructor
    · rintro ⟨z,l,e⟩
      let x : Real M := ⟨z,(M.power_spec _ _).mp (b.1 _ l)⟩
      exact ⟨x,l,by change w = M.ordered x.v (f x.v) at e;simpa only [f,view_eq] using e⟩
    rintro ⟨x,l,e⟩
    exact ⟨_,l,by simpa only [f,view_eq] using e⟩
  · intro x y l u
    rw [q _ l,indexValue,obs_eq g u,asN_v]
    exact ⟨rfl,recovered hd p (h _ _ l u)⟩
  intro y
  obtain ⟨F,a⟩ := sep U (relD (V.const G) (RV.view (V.root M)) (RV.const y))
  have s (x : Real M) : M.mem x.v F ↔ M.mem x.v U ∧ Rel G x y := by
    rw [a,view_eq]
  obtain ⟨J,j⟩ := IU823FO.replace F ((V.root M).ord ((V.const I).rd (V.root M)))
  have w (x : Real M) (l : M.mem x.v U) (u : Rel G x y) :
      read M J x.v = read M I x.v := by
    apply pick_spec (p:=M.atPair J x.v) ((j _).mpr ⟨_,(s x).mpr ⟨l,u⟩,rfl⟩)
    intro z i
    obtain ⟨_,_,e⟩ := (j _).mp i
    obtain ⟨rfl,t⟩ := op_inj (M:=M) e
    exact t
  refine ⟨J,?_,fun x l u => ⟨?_,w x l u⟩,?_⟩
  · intro z
    rw [j]
    constructor
    · rintro ⟨t,l,e⟩
      let x : Real M := ⟨t,(M.power_spec _ _).mp (b.1 _ (((a _).mp l).1))⟩
      exact ⟨x,((s x).mp l).1,((s x).mp l).2,e⟩
    rintro ⟨x,l,u,e⟩
    exact ⟨_,(s x).mpr ⟨l,u⟩,e⟩
  · rw [w x l u,q _ l]
    exact (encode _ _ _ _ _ _).ok
  intro x z l m u f e
  rw [w x l u,w z m f,q x l,q z m,indexValue,indexValue,obs_eq g u,obs_eq g f] at e
  exact (injective_index hd p (h _ _ l u) (h _ _ m f) (N.ext e)).1
end IURevealed
