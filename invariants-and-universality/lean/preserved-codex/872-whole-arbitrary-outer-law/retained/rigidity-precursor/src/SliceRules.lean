import SliceShell
namespace IU872.ZF.To823
open IU823FO Classical
noncomputable section
universe u
variable {X : Type u} {E : X → X → Prop} (z : ZFAD E)
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
local notation "ℕₘ" => N (face z)
variable {o : Fn (face z)} {f g r t : X}

theorem enum_initial (e : z.ops.Initial z.model.pairTable t) : EnumGraph o t := by
  rcases e with a|a|a|a
  · apply enumerate z (fun _ j => j = 0) _ (by compile_test)
    exact fun i j => (a _ _ i.ok).trans ⟨fun e => N.ext e,fun e => congrArg N.v e⟩
  · apply enumerate z (fun i j => j = S i) _ (by compile_test)
    exact fun i j => (a _ _ i.ok).trans ⟨fun e => N.ext e,fun e => congrArg N.v e⟩
  · apply enumerate z (fun i j => ∃ k, i = shell j k) _ (by compile_test)
    intro i j
    refine (a i.v j.v i.ok).trans ?_
    constructor
    · rintro ⟨k,v⟩
      let b : ℕₘ := ⟨k,((z.model.pairTable_spec _ _ _).mp v).2.1⟩
      exact ⟨b,N.ext (shell_eq z (i:=j) (j:=b) v)⟩
    · rintro ⟨k,rfl⟩
      exact ⟨_,shell_enc z _ _⟩
  · apply enumerate z (fun i j => ∃ k, i = shell k j) _ (by compile_test)
    intro i j
    refine (a i.v j.v i.ok).trans ?_
    constructor
    · rintro ⟨k,v⟩
      let b : ℕₘ := ⟨k,((z.model.pairTable_spec _ _ _).mp v).1⟩
      exact ⟨b,N.ext (shell_eq z (i:=b) (j:=j) v)⟩
    · rintro ⟨k,rfl⟩
      exact ⟨_,shell_enc z _ _⟩

theorem enum_search (pf : z.ops.Partial f) (hf : EnumGraph o f)
    (e : z.ops.SearchRule z.model.pairTable f t) : EnumGraph o t := by
  apply enumerate z (fun a n =>
    z.ops.App f (shell a n).v (0 : ℕₘ).v ∧
    ∀ i, i < n → ∃ w : ℕₘ, z.ops.App f (shell a i).v w.v ∧ 0 < w)
  · intro a n
    refine (e a.v n.v).trans ?_
    constructor
    · rintro ⟨⟨k,u,v⟩,p⟩
      have d := shell_eq z (i:=a) (j:=n) u
      refine ⟨d ▸ v,?_⟩
      intro i l
      obtain ⟨k,w,t,b,r⟩ := p i.v l
      have hw : E w z.ops.N := by
        exact (partial_mem z pf b).2
      let m : ℕₘ := ⟨w,hw⟩
      have eq := shell_eq z (i:=a) (j:=i) t
      exact ⟨m,eq ▸ b,(zle m).resolve_left (fun e => r (congrArg N.v e.symm))⟩
    · rintro ⟨u,v⟩
      refine ⟨⟨_,shell_enc z _ _,u⟩,?_⟩
      intro i hi
      let j : ℕₘ := ⟨i,(z.model.nat_props n.ok).1 _ hi⟩
      obtain ⟨w,p,q⟩ := v j hi
      exact ⟨_,_,shell_enc z a j,p,fun eq => ne_of_lt q (N.ext eq.symm)⟩
  · compile_test

theorem enum_pair (hf : EnumGraph o f) (hg : EnumGraph o g)
    (e : ∀ i v, z.ops.App t i v ↔ ∃ j k, z.ops.App f i j ∧ z.ops.App g i k ∧
       z.ops.Enc z.model.pairTable j k v) : EnumGraph o t := by
  apply enumerate z (fun i v => ∃ j k : ℕₘ, z.ops.App f i.v j.v ∧ z.ops.App g i.v k.v ∧
    v = shell j k)
  · intro i v
    refine (e i.v v.v).trans ?_
    constructor
    · rintro ⟨j,k,u,w,d⟩
      obtain ⟨hj,hk,_⟩ := (z.model.pairTable_spec _ _ _).mp d
      exact ⟨⟨j,hj⟩,⟨k,hk⟩,u,w,N.ext (z.model.enc_val d (shell_enc z ⟨j,hj⟩ ⟨k,hk⟩))⟩
    · rintro ⟨j,k,u,w,rfl⟩
      exact ⟨_,_,u,w,shell_enc z _ _⟩
  · compile_test

theorem enum_comp (hf : EnumGraph o f) (hg : EnumGraph o g) (pg : z.ops.Partial g)
    (e : ∀ i v, z.ops.App t i v ↔ ∃ j, z.ops.App g i j ∧ z.ops.App f j v) :
    EnumGraph o t := by
  apply enumerate z (fun i v => ∃ j : ℕₘ, z.ops.App g i.v j.v ∧ z.ops.App f j.v v.v)
  · intro i v
    refine (e i.v v.v).trans ?_
    exact ⟨fun ⟨j,a,b⟩ => ⟨⟨j,(partial_mem z pg a).2⟩,a,b⟩,fun ⟨j,a,b⟩ => ⟨_,a,b⟩⟩
  · compile_test
end
end IU872.ZF.To823
