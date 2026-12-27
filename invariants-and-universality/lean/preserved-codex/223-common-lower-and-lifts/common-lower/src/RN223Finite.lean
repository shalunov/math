import RN223Band
open IU16410 IU823FO.Machine IU222FO
open IU823FO hiding row
noncomputable section
namespace IU223FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U : M.obj}
variable {p q e L R B : M.obj}

theorem finite_induction (h : FiniteIn M J) (P : M.obj → Prop) (d : D (base M) P)
    (b : P M.empty) (step : ∀ U, M.sub U J → P U → ∀ j, M.mem j J → P (insertBit M U j)) :
    P J := by
  obtain ⟨A,w⟩ := sep (M.power J) d
  have k (z) : M.mem z A ↔ M.sub z J ∧ P z := (w z).trans
    (and_congr_left fun _ => M.power_spec _ _)
  obtain ⟨n,t,v⟩ := h
  let E := fun z : N M => ∀ U, M.sub U J → RunsThrough M U t z → M.mem U A
  have de : D (base M) (fun x => E (asN M x)) := by unfold E Sets.sub RunsThrough; fu
  have first : E 0 := by
    intro U u g
    have e : U = M.empty := by
      apply M.ext
      intro i
      rw [g]
      exact ⟨fun ⟨_,q,_⟩ => (lt0 _ q).elim,fun q => (M.empty_spec _ q).elim⟩
    exact (k _).mpr ⟨u,e.symm ▸ b⟩
  have next' (z : N M) (a : E z) : E (S z) := by
    intro U u g
    obtain ⟨V,l⟩ := sep U (p:=fun x => ∃ i : N M, i < z ∧ read M t i.v = x) (by fo)
    have sub : M.sub V J := fun x hx => u x ((l _).mp hx).1
    have v' : RunsThrough M V t z := fun x => (l x).trans ⟨And.right,fun ⟨i,hi,hx⟩ =>
      ⟨(g _).mpr ⟨i,ltS.mpr (.inr hi),hx⟩,i,hi,hx⟩⟩
    have e : U = insertBit M V (read M t z.v) := by
      apply M.ext
      intro x
      rw [g,inserted,v']
      constructor
      · rintro ⟨i,hi,rfl⟩
        rcases ltS.mp hi with rfl|p
        · exact .inr rfl
        · exact .inl ⟨_,p,rfl⟩
      · rintro (⟨i,hi,hx⟩|rfl)
        · exact ⟨i,ltS.mpr (.inr hi),hx⟩
        · exact ⟨z,next z,rfl⟩
    refine (k _).mpr ⟨u,?_⟩
    rw [e]
    exact step V sub ((k _).mp (a V sub v')).2 _ (u _ ((g _).mpr ⟨z,next z,rfl⟩))
  exact ((k J).mp (D.ind (r:=E) de first next' n J (fun _ h => h) v)).2

def entry (M : Model.{u}) (I a H L R p q e U t j : M.obj) :=
  if M.mem j U then Raw M (read M R j) (copy M L q (slot M e j) t)
  else Output M I a (read M H j) (copy M I p (slot M e j) t)

def hybrid (M : Model.{u}) (I J a H L R p q e U t : M.obj) :=
  array M J (entry M I a H L R p q e U t)

def patch (M : Model.{u}) (I J a H L R p q e U j t z : M.obj) :=
  array M J (fun k => if k=j then z else entry M I a H L R p q e U t k)

theorem entry_code (M : Model.{u}) (I a H L R p q e U t : M.obj) :
    V (base M) (entry M I a H L R p q e U t) := by
  unfold entry Raw Output slot
  cp223

theorem patch_code (M : Model.{u}) (I a H L R p q e U j t z : M.obj) :
    V (base M) (fun k => if k=j then z else entry M I a H L R p q e U t k) := by
  unfold entry Raw Output slot
  cp223

theorem d_patch {t z : Γ → M.obj} (dt : V A t) (dz : V A z)
    (I J a H L R p q e U j : M.obj) :
    V A (fun x => patch M I J a H L R p q e U j (t x) (z x)) := by
  apply V.pick (r:=fun x => ArrayOf M J
    (fun k => if k=j then z x else entry M I a H L R p q e U (t x) k)) (V.const _)
  unfold ArrayOf entry Raw Output slot
  cp223

theorem patch_outside (he : Emb M J e) (hj : M.mem j J)
    {T : M.obj} (b : Band M (slot M e j) T) (I a H L R p q U r t z : M.obj) :
    patch M I J a H L R p q e U j (splice M M.omega (diff M M.omega T) r t) z =
    patch M I J a H L R p q e U j r z := by
  apply array_eq (array_spec (patch_code _ _ _ _ _ _ _ _ _ _ _ _ _))
    (array_spec (patch_code _ _ _ _ _ _ _ _ _ _ _ _ _))
  intro k hk
  by_cases h : k = j
  · rw [ite_eq_left h,ite_eq_left h]
  have ne : slot M e k ≠ slot M e j := fun u => h (slot_inj he hk hj u)
  rw [ite_eq_right h,ite_eq_right h]
  unfold entry
  rw [copy_outside b ne,copy_outside b ne]

theorem insert_law (sec : Sections M) (f : Family M I J H)
    (lift : Lift M I J a H L R) (hp : Emb M I p) (hq : Emb M L q) (he : Emb M J e)
    (hj : M.mem j J) (U B : M.obj) :
    Typical M M.omega (fun t => M.mem (hybrid M I J a H L R p q e U t) B) ↔
    Typical M M.omega (fun t => M.mem (hybrid M I J a H L R p q e (insertBit M U j) t) B) := by
  by_cases h : M.mem j U
  · have eq : insertBit M U j = U := M.ext _ _ fun x =>
      (inserted _ _ _ _).trans ⟨fun v => v.elim id (fun e => e.symm ▸ h),Or.inl⟩
    rw [eq]
  let P := fun t z => M.mem (patch M I J a H L R p q e U j t z) B
  have s := substitute sec (f j hj) (lift j hj) hp hq (slot M e j) P
    (by intro r; unfold P; apply V.mem _ (V.const _); apply d_patch <;> fo)
    (by intro r; unfold P; apply V.mem _ (V.const _); apply d_patch <;> (try unfold Output) <;> cp223)
    (by intro r; unfold P; apply V.mem _ (V.const _); apply d_patch <;> (try unfold Raw) <;> cp223)
    (by unfold P; apply V.mem _ (V.const _); apply d_patch <;> (try unfold Output) <;> cp223)
    (by unfold P; apply V.mem _ (V.const _); apply d_patch <;> (try unfold Raw) <;> cp223)
    (fun _ u r t z => iff_of_eq (congrArg (fun x => M.mem x B)
      (patch_outside he hj u _ _ _ _ _ _ _ _ r t z)))
  refine Iff.trans (typical_congr ?_) (s.trans (typical_congr ?_))
  · intro t _
    apply iff_of_eq
    apply congrArg (fun x => M.mem x B)
    apply array_eq (array_spec (entry_code _ _ _ _ _ _ _ _ _ _ _))
      (array_spec (patch_code _ _ _ _ _ _ _ _ _ _ _ _ _))
    intro k _
    by_cases eq : k=j
    · subst k
      rw [ite_eq_left rfl,entry,ite_eq_right h]
    · rw [ite_eq_right eq]
  · intro t _
    apply iff_of_eq
    apply congrArg (fun x => M.mem x B)
    apply array_eq (array_spec (patch_code _ _ _ _ _ _ _ _ _ _ _ _ _))
      (array_spec (entry_code _ _ _ _ _ _ _ _ _ _ _))
    intro k _
    by_cases eq : k=j
    · subst k
      rw [ite_eq_left rfl,entry,ite_eq_left ((inserted _ _ _ _).mpr (.inr rfl))]
    · rw [ite_eq_right eq]
      simp only [entry,inserted,eq,or_false]

end IU223FO
