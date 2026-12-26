import IU841Capacity

/-! Local removal of the pure remainder, on the original carrier. -/
open FirstOrder
namespace IU841.Data
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K L R S P T D Z η : M}

def plusLaw (d : Data M) (A B C : M) :=
  ∀ a x y z, ap A a x → ap B a y → ap C a z → d.plus x y z
def positive (d : Data M) (A : M) := ∃ v, ap A d.Y v ∧ v ≠ d.O
def shrunk (d : Data M) (n p q : M) :=
  ∀ a x y, ap p a x → ap q a y →
    ∀ i j v, d.na n i j → ap x i v → ap y j v
def noHit (d : Data M) (L K : M) :=
  ∀ V, d.test L V → d.AE L (fun x => read K (d.hit V x) d.O)

/-- The two protected inputs, for the very same membership structure.
No proof of either field is asserted here. -/
structure Protected (d : Data M) (L : M) : Prop where
  comparison : ∀ K, d.prob d.Y K → ∃ R, d.largest K R
  positivePart : ∀ τ, d.prob d.Y τ → d.noHit L τ →
    ∃ σ, d.represented σ ∧ below σ τ ∧ d.positive σ

/-- Finite-law operations used in the remainder argument. Multiplication by
2^(-n) is expressed by the index shift of the dyadic integer codes. -/
structure FiniteOps (d : Data M) : Prop where
  restrict : ∀ K D, d.finite K → sub D d.Y → ∃ S, d.finite S ∧ restrictOff K S D
  subtract : ∀ S R, d.finite S → d.finite R → below R S →
    ∃ P, d.finite P ∧ d.plusLaw R P S
  normalize : ∀ P, d.finite P → d.positive P →
    ∃ τ n B, d.prob d.Y τ ∧ d.ac P τ ∧ d.N n ∧ d.finite B ∧
      d.shrunk n τ B ∧ below B P
  scaleRep : ∀ n A, d.N n → d.represented A → d.positive A →
    ∃ B, d.represented B ∧ d.positive B ∧ d.shrunk n A B
  scaleMono : ∀ n A B X Y, d.N n → d.finite A → d.finite B → d.finite X →
    d.finite Y → d.shrunk n A X → d.shrunk n B Y → below A B → below X Y
  addRep : ∀ A B, d.represented A → d.represented B →
    ∃ C, d.represented C ∧ d.plusLaw A B C
  sameMass : ∀ K, d.finite K → ∀ a b x y, ap K a x → ap K b y →
    d.Null K (apart (el a) (el b)) → x = y
  sumMono : ∀ a b c b' c', d.plus a b c → d.plus a b' c' → le b b' → le c c'
  cancel : ∀ x y z, d.plus x y z → (le z x ↔ y = d.O) ∧
    (y = d.O → x = z) ∧ le y z
  bottom : ∀ x, d.num x → le x d.O → x = d.O

theorem finite.val (h : d.finite K) {a : M} (ha : sub a d.Y) :
    ∃ v, d.num v ∧ ap K a v := (h.1.2 a ha).exists

theorem finite.trans (hk : d.finite K) (hs : d.finite S) (h : below K S)
    (k : below S P) : below K P := by
  intro a u v hu hv
  obtain ⟨w,hw,ha⟩ := hs.val (apTyped hk.1.1 hu).1
  exact num_le_trans hw (apTyped hk.1.1 hu).2 (h _ _ _ hu ha) (k _ _ _ ha hv)

theorem finite.restrictBound (hk : d.finite K) (r : d.Regularity)
    (hr : restrictOff K S D) : below S K := by
  intro a u v hu hv
  obtain ⟨b,hb,hp⟩ := hr a u hu
  exact r.mono _ hk b a _ _ hp hv fun t ht => ((hb _).mp ht).1

theorem finite.belowAc (hr : d.finite R) (hk : d.finite K)
    (f : d.FiniteOps) (hb : below R K) : d.ac K R := by
  intro a ha
  obtain ⟨u,hu,hh⟩ := hr.val (apTyped hk.1.1 ha).1
  exact f.bottom _ hu (hb _ _ _ hh ha) ▸ hh

theorem supportedBound (f : d.FiniteOps)
    (hk : d.finite K) (hr : d.finite R) (hbnd : below R K)
    (hs : restrictOff K S D) (hn : d.Null R (el D)) : below R S := by
  intro a x y hx hy
  obtain ⟨b,hb,hby⟩ := hs a y hy
  obtain ⟨z,_,hz⟩ := hr.val (apTyped hk.1.1 hby).1
  have he : x = z := by
    apply f.sameMass _ hr a b x z hx hz
    apply hn.mono
    intro t ht
    by_contra he
    exact ht ⟨fun ha => (hb _).mpr ⟨ha,he⟩,fun ha => ((hb _).mp ha).1⟩
  rw [he]
  exact hbnd b z y hz hby

theorem killCommon (h : d.Inputs K) (hl : d.fair L) (f : d.FiniteOps)
    (i : d.Ideals L R) (hr : d.finite R) (hb : below R K)
    (ha : d.AB L K T D Z)
    (hn : d.AE L (fun x => read R (d.hit T x) d.O)) : d.Null R (el D) := by
  have ham := h.sameAE (ha.transfer (hr.belowAc h.prior.1 f hb))
  obtain ⟨x,_,he,⟨a,hs,h0⟩⟩ := h.witness hl (i.inter ham hn)
  have hh : d.Null R (d.hit T x) := ⟨a,h0,fun y hy => (hs _).mpr hy⟩
  apply (i.merge he hh).mono
  intro y hy
  by_cases hp : d.hit T x y
  · exact .inr hp
  · exact .inl (fun heq => hp (heq.mpr hy))

theorem avoidsRestriction (h : d.Inputs K) (i : d.Ideals L K) (hs : d.finite S)
    (hres : restrictOff K S D) (hav : d.Avoids L K D) : d.noHit L S := by
  intro V hv
  refine (hav V hv).mono ?_
  intro x _ hn
  obtain ⟨a,ha,he⟩ := h.sectionSet V x
  obtain ⟨v,_,hv'⟩ := hs.val ha
  obtain ⟨b,hb,hb'⟩ := hres a v hv'
  have hb0 := i.down b (apTyped h.prior.1.1.1 hb').1
    (hn.mono (fun y hy => ⟨(he _).mp ((hb _).mp hy).1,((hb _).mp hy).2⟩))
  exact ⟨a,he,apUnique h.prior.1.1 hb' hb0 ▸ hv'⟩

theorem noHit.transfer (hn : d.noHit L S) (hac : d.ac S P) : d.noHit L P := by
  intro V hv
  refine (hn V hv).mono ?_
  rintro x _ ⟨a,ha,h0⟩
  exact ⟨a,ha,hac _ h0⟩

theorem exhaust (f : d.FiniteOps) (r : d.Regularity)
    (a : d.Protected L) (lr : d.largest K R) (hs : d.finite S)
    (hb : below S K) (hw : below R S) (hn : d.noHit L S) :
    ∀ b x y, ap R b x → ap S b y → x = y := by
  have hr : d.finite R := lr.1.1
  obtain ⟨P,hp,had⟩ := f.subtract S R hs hr hw
  have hps : below P S := by
    intro b x y hx hy
    obtain ⟨v,_,hv⟩ := hr.val (apTyped hp.1.1 hx).1
    exact (f.cancel _ _ _ (had _ _ _ _ hv hx hy)).2.2
  have no : ¬ d.positive P := by
    intro hpos
    obtain ⟨τ,n,B,ht,hac,hnum,hb',hsb,hbp⟩ := f.normalize _ hp hpos
    have hnt := hn.transfer (fun b hy => hac b (hp.belowAc hs f hps b hy))
    obtain ⟨A,ha,hat,hpos'⟩ := a.positivePart _ ht hnt
    obtain ⟨X,hx,hxp,hsx⟩ := f.scaleRep n A hnum ha hpos'
    have hxb := f.scaleMono n A τ X B hnum ha.1 ht.1 hx.1 hb' hsx hsb hat
    have hxf : d.finite X := hx.1
    have hxp' := hxf.trans hb' hxb hbp
    obtain ⟨C,hc,hadd⟩ := f.addRep R X lr.1 hx
    have hcs : below C S := by
      intro b x y hbx hby
      have ht' := (apTyped hs.1.1 hby).1
      obtain ⟨u,_,hu⟩ := hr.val ht'
      obtain ⟨v,_,hv⟩ := hxf.val ht'
      obtain ⟨z,_,hz⟩ := hp.val ht'
      exact f.sumMono _ _ _ _ _ (hadd _ _ _ _ hu hv hbx)
        (had _ _ _ _ hu hz hby) (hxp' _ _ _ hv hz)
    have hcf : d.finite C := hc.1
    have hcr := lr.2.2 _ hc (hcf.trans hs hcs hb)
    obtain ⟨v,hv,hh⟩ := hxp
    obtain ⟨u,_,hu⟩ := hr.val (subRefl _)
    obtain ⟨w,_,hcw⟩ := hcf.val (subRefl _)
    exact hh ((f.cancel _ _ _ (hadd _ _ _ _ hu hv hcw)).1.mp (hcr _ _ _ hcw hu))
  intro b x y hx hy
  obtain ⟨u,hu,ha⟩ := hp.val (apTyped hr.1.1 hx).1
  obtain ⟨v,_,hv⟩ := hp.val (subRefl _)
  have hv0 : v = d.O := Classical.byContradiction (fun ne => no ⟨v,hv,ne⟩)
  rw [hv0] at hv
  exact (f.cancel _ _ _ (had _ _ _ _ hx ha hy)).2.1
    (f.bottom _ hu (r.mono _ hp _ _ _ _ ha hv (apTyped hr.1.1 hx).1))

end IU841.Data
