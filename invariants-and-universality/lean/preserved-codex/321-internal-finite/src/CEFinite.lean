import CEObjects
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

/-- Kuratowski finiteness, with the induction families themselves internal. -/
def Small (M : Model.{u}) (a : M.obj) :=
  ∀ F, M.mem M.empty F →
    (∀ b x, M.mem b F → M.sub b a → M.mem x a → M.mem (add M b x) F) → M.mem a F

theorem dsmall (e : V A f) : D A (fun t => Small M (f t)) := by unfold Small; ob
macro "fiobj" : tactic => `(tactic| repeat' (first | objstep | with_reducible apply dsmall))

theorem inductionSet {p : M.obj → Prop} (d : D (base M) p) (s : Small M a)
    (h₀ : p M.empty) (hs : ∀ b x, M.sub b a → M.mem x a → p b → p (add M b x)) : p a := by
  obtain ⟨F,h⟩ := sep (M.power a) d
  refine ((h _).mp (s F ((h _).mpr ⟨(M.power_spec _ _).mpr (emsub _),h₀⟩) ?_)).2
  intro b x hb bs hx
  refine (h _).mpr ⟨(M.power_spec _ _).mpr ?_,hs b x bs hx ((h _).mp hb).2⟩
  intro z hz
  rcases (mem_add _ _ _).mp hz with h|rfl
  · exact bs _ h
  · exact hx

theorem small_empty (M : Model.{u}) : Small M M.empty := fun _ e _ => e
theorem addsub (a x : M.obj) : M.sub a (add M a x) :=
  fun _ h => (mem_add _ _ _).mpr (.inl h)
theorem memSelf (a x : M.obj) : M.mem x (add M a x) := (mem_add _ _ _).mpr (.inr rfl)
theorem Small.more (s : Small M a) (x : M.obj) : Small M (add M a x) := by
  intro F hf step
  exact step a x (s F hf fun b y hy h h' =>
    step b y hy (subtrans h (addsub a x)) (addsub a x y h')) (addsub _ _) (memSelf _ _)
theorem nsmall (n : N M) : Small M n.v := by
  apply D.ind (r:=fun n => Small M n.v) _ (small_empty _) (fun i ih => ih.more i.v) n
  fiobj
theorem Small.down (s : Small M a) (h : M.sub b a) : Small M b := by
  have k : Small M (cap M a b) := by
    apply inductionSet (p:=fun v => Small M (cap M v b)) _ s _ _
    · fiobj
    · rw [cap_eq (emsub _)]; exact small_empty _
    intro v x _ _ ih
    by_cases hx : M.mem x b
    · have e : cap M (add M v x) b = add M (cap M v b) x := by
        apply M.ext; intro z; rw [mem_cap,mem_add,mem_add,mem_cap]
        by_cases h : z = x
        · subst z; simp [hx]
        · simp [h]
      rw [e]; exact ih.more x
    · have e : cap M (add M v x) b = cap M v b := by
        apply M.ext; intro z; rw [mem_cap,mem_cap,mem_add]
        by_cases h : z = x
        · subst z; simp [hx]
        · simp [h]
      rw [e]; exact ih
  rwa [cap_symm,cap_eq h] at k

theorem Small.union (s : Small M a) (t : Small M b) : Small M (un M a b) := by
  apply inductionSet (p:=fun v => Small M (un M a v)) _ t _ _
  · fiobj
  · have e : un M a M.empty = a := M.ext _ _ fun z => by rw [mem_un]; simp [M.empty_spec]
    rwa [e]
  intro v x _ _ ih
  have e : un M a (add M v x) = add M (un M a v) x :=
    M.ext _ _ fun z => by rw [mem_un,mem_add,mem_add,mem_un,or_assoc]
  rw [e]; exact ih.more x

theorem Small.image (s : Small M a) {p : M.obj → M.obj} (d : V (base M) p) :
    Small M (img M a p) := by
  have e : V (base M).up (fun v => p v.2) := by
    apply V.pull (r:=Prod.snd) d
    intro t h
    rcases h with rfl|⟨x,rfl⟩
    · exact .inl rfl
    · exact Ctx.param _ _
  apply inductionSet (p:=fun v => Small M (img M v p)) _ s _ _
  · exact dsmall (dimg (p:=fun _ => p) (V.root M) e)
  · have h : img M M.empty p = M.empty :=
      M.ext _ _ fun z => by rw [mem_img _ d]; simp [M.empty_spec]
    rw [h]; exact small_empty _
  intro v x _ _ ih
  have h : img M (add M v x) p = add M (img M v p) (p x) := by
    apply M.ext; intro z; rw [mem_img _ d,mem_add,mem_img _ d]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rcases (mem_add _ _ _).mp hy with h|rfl
      · exact .inl ⟨y,h,rfl⟩
      · exact .inr rfl
    · rintro (⟨y,hy,rfl⟩|rfl)
      · exact ⟨_,addsub v x y hy,rfl⟩
      · exact ⟨_,memSelf _ _,rfl⟩
  rw [h]; exact ih.more (p x)

theorem Small.power (s : Small M a) : Small M (M.power a) := by
  apply inductionSet (p:=fun v => Small M (M.power v)) _ s _ _
  · fiobj
  · have h : M.sub (M.power M.empty) (add M M.empty M.empty) := by
      intro z h
      rw [subeq ((M.power_spec _ _).mp h) (emsub z)]
      exact memSelf _ _
    exact ((small_empty M).more _).down h
  intro v x _ _ ih
  have d : V (base M) (fun b => add M b x) := by ob
  refine (ih.union (ih.image d)).down ?_
  intro z hz
  have k := (M.power_spec _ _).mp hz
  apply (mem_un _ _ _).mpr
  by_cases hx : M.mem x z
  · right
    refine (mem_img _ d _).mpr ⟨cap M z v,(M.power_spec _ _).mpr
      (fun y h => ((mem_cap _ _ _).mp h).2),?_⟩
    apply M.ext; intro y; rw [mem_add,mem_cap]
    constructor
    · intro h
      exact ((mem_add _ _ _).mp (k y h)).elim (fun e => .inl ⟨h,e⟩) Or.inr
    · rintro (⟨h,_⟩|rfl)
      · exact h
      · exact hx
  · exact .inl ((M.power_spec _ _).mpr fun y h =>
      ((mem_add _ _ _).mp (k y h)).elim id fun e => (hx (e ▸ h)).elim)

theorem Small.product (s : Small M a) (t : Small M b) : Small M (prod M a b) := by
  refine (s.union t).power.power.down ?_
  intro z hz
  obtain ⟨x,y,hx,hy,rfl⟩ := (mem_prod _ _ _).mp hz
  have l := (mem_un a b x).mpr (.inl hx)
  have r := (mem_un a b y).mpr (.inr hy)
  apply (M.power_spec _ _).mpr
  intro u hu
  rcases (M.pair_spec _ _ _).mp hu with rfl|rfl <;>
    apply (M.power_spec _ _).mpr <;> intro w hw <;>
    rcases (M.pair_spec _ _ _).mp hw with rfl|rfl <;> assumption

/-- Internal finite directed multiplication. The induction is over all coded
members of F. The upper bound constructed by each step may itself lie in F. -/
theorem greatest (s : Small M a) (h : M.mem b a)
    (mul : ∀ x y, M.mem x a → M.mem y a → ∃ z, M.mem z a ∧ M.sub x z ∧ M.sub y z) :
    ∃ z, M.mem z a ∧ ∀ x, M.mem x a → M.sub x z := by
  apply inductionSet (p:=fun v => ∃ z, M.mem z a ∧ ∀ x, M.mem x v → M.sub x z) _ s _ _
  · ob
  · exact ⟨b,h,fun x hx => (M.empty_spec x hx).elim⟩
  intro v x _ hx ih
  obtain ⟨y,hy,m⟩ := ih
  obtain ⟨z,hz,l,r⟩ := mul y x hy hx
  refine ⟨z,hz,fun w hw => ?_⟩
  rcases (mem_add _ _ _).mp hw with k|rfl
  · exact subtrans (m w k) l
  · exact r

end CE321
