import PinsModel224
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

def OldAt (M : Model.{u}) (I G a f J H p t o r : M.obj) :=
  ∃ y, M.mem y (out M I G a f t r) ∧ Aligned M I a J p r y ∧
    oldOrbit M J H (Unmarked M J p) y = o

theorem old_constant (m : FairFacts M) (decomp : Unordered M)
    (ci : CountableIn M I) (cj : CountableIn M J)
    (ha : IU222FO.Rows M I a) (act : Action M J H) (co : CompactOn M J H)
    (hf : M.mem f (Witness M I G J H T)) (ht : M.mem t T)
    (pr : ProperPattern M I a J b p) {O : M.obj} (n : Typical M I (Normal M I G a f J b p t O)) :
    ∃ o, M.mem o (orbits M (Unmarked M J p) (induced M J H (Unmarked M J p))) ∧
      Typical M I (OldAt M I G a f J H p t o) := by
  obtain ⟨v,l⟩ := old_reference m decomp ci cj ha act co hf ht
  have z := old_decisions m ci cj ha G f p t v
  obtain ⟨r,hr,nr,sr,zr⟩ := realize m ci (typical_pair n (typical_pair l z))
  obtain ⟨y,hy,al⟩ := nr.1
  have ho := out_valid ha hf ht hr
  have dy := ((IU224.rep_iff act ho _).mp hy).1
  refine ⟨_,old_valid (H:=H) (old_sub p) dy,(typical_pair n z).imp ?_⟩
  rintro w hw ⟨nw,zw⟩
  obtain ⟨x,hx,ax⟩ := nw.1
  have ou := out_valid ha hf ht hw
  have dx := ((IU224.rep_iff act ou _).mp hx).1
  refine ⟨x,hx,ax,Eq.symm (old_compact act co (old_sub p) dx ?_)⟩
  intro F hF
  obtain ⟨s,hs,k,g⟩ := old_test cj hy al (sr _ hy) hF
  obtain ⟨a₀,h₀,b₀,c₀⟩ := (zw _ hs).mpr ((zr _ hs).mp k)
  obtain ⟨h,hh,e⟩ := orbit_compare act ou h₀ hx
  exact ⟨h,hh,fix_marked act pr hh b₀ ax e,fun j hj =>
    (e _ (old_sub p _ (hF.1 _ hj))).trans (g _ c₀ _ hj)⟩

theorem old_unique (m : FairFacts M) (ci : CountableIn M I)
    (ha : IU222FO.Rows M I a) (act : Action M J H) (hf : M.mem f (Witness M I G J H T))
    (ht : M.mem t T) (pr : ProperPattern M I a J b p)
    (h₀ : Typical M I (OldAt M I G a f J H p t o)) (h₁ : Typical M I (OldAt M I G a f J H p t v)) :
    o = v := by
  obtain ⟨r,hr,⟨x,hx,a₀,rfl⟩,y,hy,a₁,rfl⟩ := realize m ci (typical_pair h₀ h₁)
  have ho := out_valid ha hf ht hr
  obtain ⟨h,hh,k⟩ := orbit_compare act ho hx hy
  exact (old_eq act (old_sub p) ((IU224.rep_iff act ho _).mp hy).1).mpr
    ⟨h,hh,fix_marked act pr hh a₀ a₁ k,fun _ e => k _ (old_sub p _ e)⟩

def ReadsOld (M : Model.{u}) (I G a f J H p t o : M.obj) :=
  M.mem o (orbits M (Unmarked M J p) (induced M J H (Unmarked M J p))) ∧
  Typical M I (OldAt M I G a f J H p t o)

theorem readsOldD {t o : Γ → M.obj} (v : V A t) (w : V A o) :
    D A (fun x => ReadsOld M I G a f J H p (t x) (o x)) := by
  apply D.and (w.mem (V.const _))
  apply d_typical (V.const _)
  unfold OldAt Aligned out mark oldOrbit IU224.restrict
  repeat' first | with_reducible apply d_support | with_reducible apply IU224.graphV |
    with_reducible apply IU224.orbitV | with_reducible apply IU224.drawV | fc1
  all_goals place224

theorem old_map (m : FairFacts M) (decomp : Unordered M)
    (ci : CountableIn M I) (cj : CountableIn M J)
    (ha : IU222FO.Rows M I a) (act : Action M J H) (co : CompactOn M J H)
    (hf : M.mem f (Witness M I G J H T)) (u : UF M T U) (c : M.mem C U)
    (pr : ProperPattern M I a J b p)
    (n : ∀ t, M.mem t C → ∃ O, Typical M I (Normal M I G a f J b p t O)) :
    ∃ g, IU224.Maps M T (orbits M (Unmarked M J p) (induced M J H (Unmarked M J p))) g ∧
      ∀ t, M.mem t C → Typical M I (OldAt M I G a f J H p t (read M g t)) := by
  have ex (t) (ht : M.mem t C) : ∃ o, ReadsOld M I G a f J H p t o :=
    old_constant m decomp ci cj ha act co hf (u.sub _ c _ ht) pr (n t ht).choose_spec
  obtain ⟨v,hv⟩ := large_point u c
  obtain ⟨o,ho,_⟩ := ex v hv
  let F := fun t => if M.mem t C then pick o (ReadsOld M I G a f J H p t) else o
  have d : V (base M) F := by
    unfold F
    apply V.ite
    · fo
    · apply V.pick (r:=ReadsOld M I G a f J H p) (V.const _)
      exact readsOldD (V.root _).up (V.last _)
    exact V.const _
  have a₀ (t) (ht : M.mem t C) : ReadsOld M I G a f J H p t (F t) := by
    unfold F; rw [ite_eq_left ht]
    exact IU224.unique (ex _ ht) fun _ _ l r =>
      old_unique m ci ha act hf (u.sub _ c _ ht) pr l.2 r.2
  let g := array M T F
  have r (t) (ht : M.mem t T) : read M g t = F t := array_read (array_spec d) ht
  refine ⟨g,⟨fun t ht => ?_,fun z => ?_⟩,fun t ht => ?_⟩
  · rw [r _ ht]
    by_cases h : M.mem t C
    · exact (a₀ t h).1
    unfold F; rwa [ite_eq_right h]
  · exact (array_spec d z).trans (exists_congr fun t => and_congr_right fun ht => by rw [r _ ht])
  rw [r _ (u.sub _ c _ ht)]
  exact (a₀ _ ht).2

end Joined224
