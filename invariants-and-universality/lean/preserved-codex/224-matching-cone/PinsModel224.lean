import OldOrbit224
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

def OldPins (M : Model.{u}) (I G a f J p t v s r : M.obj) :=
  ∃ y, M.mem y (out M I G a f t r) ∧ Aligned M I a J p r y ∧
    ∀ j k, M.atPair s j k → read M y j = read M v k

theorem old_decisions (m : FairFacts M) (ci : CountableIn M I) (cj : CountableIn M J)
    (ha : IU222FO.Rows M I a) (G f p t v : M.obj) :
    Typical M I (fun r => ∀ s, Head M (IU224.Cross M J J) s →
      (OldPins M I G a f J p t v s r ↔ Typical M I (OldPins M I G a f J p t v s))) := by
  have d : D (base M).up (fun u => OldPins M I G a f J p t v u.1 u.2) := by
    unfold OldPins out Aligned mark Sets.atPair
    repeat' first | with_reducible apply d_support | with_reducible apply IU224.orbitV |
      with_reducible apply IU224.drawV | fc1
  have g := row_decisions m ci (heads_countable (square cj))
    (P:=OldPins M I G a f J p t v) d (by
      intro s r w hr hw k
      unfold OldPins Aligned
      simp only [flip_out ha hr hw k,flip_mark (a:=a) _ _ k])
  exact g.imp fun _ _ h s hs => h _ ((head_spec _ _ _).mpr hs)

theorem old_reference (m : FairFacts M) (decomp : Unordered M)
    (ci : CountableIn M I) (cj : CountableIn M J)
    (ha : IU222FO.Rows M I a) (act : Action M J H) (co : CompactOn M J H)
    (hf : M.mem f (Witness M I G J H T)) (ht : M.mem t T) :
    ∃ v, Typical M I (fun r => ∀ y, M.mem y (out M I G a f t r) →
      ∀ j, M.mem j J → mark M I a r y j = M.empty →
      ∃ k, M.mem k J ∧ read M y j = read M v k) := by
  obtain ⟨_,_,q⟩ := supports decomp ci cj ha act (compact_orbits act co) hf ht
  obtain ⟨u,hu,g⟩ := realize m ci q
  have ho := out_valid ha hf ht hu
  obtain ⟨v,dv,e⟩ := (IU224.orbits_mem _ _ _).mp ho
  have hv := (IU224.rep_iff act ho _).mpr ⟨dv,e.symm⟩
  refine ⟨v,q.imp fun r _ s y hy j hj l => ?_⟩
  have a₀ := (s j hj _).2.mpr ⟨⟨y,hy,rfl⟩,l⟩
  obtain ⟨⟨w,hw,eq⟩,_⟩ := (g j hj _).2.mp a₀
  obtain ⟨h,hh,k⟩ := orbit_compare act ho hw hv
  exact ⟨_,(act.maps _ hh).1 j hj,eq.symm.trans (k _ hj).symm⟩

theorem old_test {v : M.obj} (cj : CountableIn M J) (hy : M.mem y (out M I G a f t r))
    (al : Aligned M I a J p r y)
    (cover : ∀ j, M.mem j J → mark M I a r y j = M.empty →
      ∃ k, M.mem k J ∧ read M y j = read M v k)
    (hF : Head M (Unmarked M J p) F) :
    ∃ s, Head M (IU224.Cross M J J) s ∧ OldPins M I G a f J p t v s r ∧
      ∀ w, (∀ j k, M.atPair s j k → read M w j = read M v k) →
        ∀ j, M.mem j F → read M w j = read M y j := by
  obtain ⟨e,q⟩ := cj
  let P := fun j n => ∃ k, M.mem k J ∧ read M y j = read M v k ∧ serial M e k = n
  let R := fun j k => M.mem k J ∧ read M y j = read M v k ∧
    IU823FO.Machine.Smallest (P j) (serial M e k)
  let pickK := fun j => pick M.empty (R j)
  have d : V (base M) pickK := by
    apply V.pick (r:=R) (V.const _)
    unfold R IU823FO.Machine.Smallest P serial; fo
  have a (j) (hj : M.mem j F) : M.mem (pickK j) J ∧ read M y j = read M v (pickK j) := by
    obtain ⟨u,h⟩ := (unmarked_mem _).mp (hF.1 j hj)
    obtain ⟨k,hk,l⟩ := cover j u ((al j u).trans h)
    obtain ⟨n,z⟩ := IU823FO.Machine.least (P:=P j) (by unfold P serial; fo)
      ⟨_,k,hk,l,rfl⟩
    obtain ⟨w,hw,eq,rfl⟩ := z.1
    have g : pickK j = w := pick_spec (p:=R j) ⟨hw,eq,z⟩
      (fun _ s => serial_unique (e:=e) q s.1 hw (s.2.2.eq z))
    rw [g]; exact ⟨hw,eq⟩
  obtain ⟨s,u⟩ := replace F ((V.root M).ord d)
  have k (i j) (h : M.atPair s i j) : M.mem i F ∧ j = pickK i := by
    obtain ⟨x,hx,g⟩ := (u _).mp h
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) g
    exact ⟨hx,rfl⟩
  refine ⟨s,⟨?_,fin_image hF.2 ((V.root M).ord d) u⟩,⟨y,hy,al,?_⟩,
    fun w b i hi => (b _ _ ((u _).mpr ⟨i,hi,rfl⟩)).trans (a i hi).2.symm⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (u x).mp hx
    exact (IU224.cross_mem _ _ _ _).mpr ⟨old_sub _ _ (hF.1 _ hi),(a _ hi).1⟩
  intro i j h
  obtain ⟨hi,rfl⟩ := k i j h
  exact (a i hi).2

end Joined224
