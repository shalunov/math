import Marked224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}
open IU224 (Action Preserves Layout UF Witness orbits out)
variable {i j t v s w p q h B C : M.obj}

theorem cross_count (ci : CountableIn M I) (cj : CountableIn M J) :
    CountableIn M (IU224.Cross M I J) := by
  obtain ⟨f,a,u⟩ := ci
  obtain ⟨g,b,v⟩ := cj
  let n := fun z => cp (serial M f (IU224.fst M z)) (serial M g (IU224.snd M z))
  have d : Num (base M) n := by
    unfold n serial IU224.fst IU224.snd
    apply Num.cp <;> apply Num.norm <;> apply V.rd <;>
      first | exact V.const _ | (apply V.pick; exact V.const _; fo)
  have ex (z) (hz : M.mem z (IU224.Cross M I J)) :
      ∃ x y, M.mem x I ∧ M.mem y J ∧ z = M.ordered x y := by
    unfold IU224.Cross at hz
    exact ((IU224.on_iff _ (p:=fun z => ∃ x y, M.mem x I ∧ M.mem y J ∧
      z = M.ordered x y) (by fo) _).mp hz).2
  have e := array_spec (I:=IU224.Cross M I J) d.v
  refine ⟨_,fun z hz => by rw [array_read e hz]; exact (n z).ok,?_⟩
  intro z w hz hw k
  rw [array_read e hz,array_read e hw] at k
  obtain ⟨i,j,hi,hj,rfl⟩ := ex _ hz
  obtain ⟨p,q,hp,hq,rfl⟩ := ex _ hw
  simp only [n,(IU224.parts i j).1,(IU224.parts i j).2,
    (IU224.parts p q).1,(IU224.parts p q).2] at k
  obtain ⟨l,r⟩ := cp_inj (N.ext k)
  rw [serial_unique (e:=f) ⟨a,u⟩ hi hp l,serial_unique (e:=g) ⟨b,v⟩ hj hq r]

theorem outer_decisions (ad : AD M) (u : UF M T U) (c : CountableIn M B)
    {P : M.obj → M.obj → Prop} (d : D (base M).up (fun x => P x.1 x.2)) :
    ∃ C, M.mem C U ∧ ∀ t, M.mem t C → ∀ v, M.mem v C → ∀ s, M.mem s B → (P s t ↔ P s v) := by
  obtain ⟨g,p,q⟩ := c
  let Q := fun n s => M.mem s B ∧ read M g s = n
  let inv := fun n => pick M.empty (Q n)
  have di : V (base M) inv := by apply V.pick (r:=Q) (V.const _); unfold Q; fo
  let W := fun s => IU224.onSet M T (P s)
  have dw : V (base M) W := IU224.setV T (shift d)
  let F := fun n => read M (array M B W) (inv n)
  have df : V (base M) F := (V.const _).rd di
  obtain ⟨C,h,k⟩ := IU224.simultaneous ad u df
  refine ⟨C,h,fun t ht v hv s hs => ?_⟩
  let n : N M := ⟨_,p _ hs⟩
  have iv : inv n.v = s := pick_spec (p:=Q n.v) ⟨hs,rfl⟩ fun _ l => q _ _ l.1 hs l.2
  have mem (t) : M.mem t (F n.v) ↔ M.mem t T ∧ P s t := by
    unfold F; rw [iv,array_read (array_spec dw) hs]
    have p₀ : D (base M) (P s) := by
      apply D.pull (r:=fun t => (s,t)) d
      intro x hx
      rcases hx with rfl|⟨y,hy,rfl⟩
      · exact .inl rfl
      rcases hy with rfl|⟨z,rfl⟩ <;> exact Ctx.param _ _
    exact IU224.on_iff T p₀ _
  have sub : M.sub (F n.v) T := fun _ z => ((mem _).mp z).1
  rw [← and_iff_right (u.sub _ h t ht) (b:=P s t),← and_iff_right (u.sub _ h v hv) (b:=P s v),
    ← mem,← mem,k t ht n sub,k v hv n sub]

theorem row_decisions (m : FairFacts M) (ci : CountableIn M I) (c : CountableIn M B)
    {P : M.obj → M.obj → Prop} (d : D (base M).up (fun x => P x.1 x.2))
    (flip : ∀ s r v, IU222FO.Rows M I r → IU222FO.Rows M I v → FlipPair M I r v →
      (P s r ↔ P s v)) :
    Typical M I (fun r => ∀ s, M.mem s B → (P s r ↔ Typical M I (P s))) := by
  apply m.simultaneous ci c (fun s r => (P s r ↔ Typical M I (P s)))
  · exact d.iff (d_typical (V.const _) d).up
  intro s _
  have p₀ : D (base M) (P s) := by
    apply D.pull (r:=fun t => (s,t)) d
    intro x hx
    rcases hx with rfl|⟨y,hy,rfl⟩
    · exact .inl rfl
    rcases hy with rfl|⟨z,rfl⟩ <;> exact Ctx.param _ _
  rcases m.zero_one ci (P s) p₀ (flip s) with h|h
  · exact h.imp fun _ _ v => iff_of_true v h
  have no : ¬Typical M I (P s) := fun a =>
    let ⟨_,_,z⟩ := realize m ci (typical_pair a
      (Q:=fun t => ¬P s t) (Null.subset h (fun _ _ => not_not.mp)))
    z.2 z.1
  exact Null.subset h (fun r _ a => byContradiction (fun b => a (iff_of_false b no)))

end Joined224
