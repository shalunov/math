import PresentedExclusion1796

noncomputable section
namespace IU1796.WordHost
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension UniformSpace
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}}

attribute [local instance] realSpace restricted codedSpace
open IU1796.Groups ZeroQuot
variable {F : Subfield ℝ}

def Misses (G : Generic M C.{u}) (m : Model G K fixedTheta) (sl : Slots M C.{u})
    (h : Selector.Closed M) (k : ClosedWords M)
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G) (p : F) (hp : 2 < p)
    (J : Type u) (L : W.{u}) :=
  ∃ (V : Field.{u}) (q : ℚ) (f : Frame V q),
    2 < (q : ℝ) ∧ (q : ℝ) < p.val ∧ BanachField q V ∧
    Own M (tests V) ∧ Interpreted G (tests V) ∧ Has M (cuts f) ∧ Code h G p.val (cuts f) ∧
    ∃ H : Selector.Host h G hf pw p hp (cuts f),
      AlgebraNames m sl hf H.P H.T ∧ ExactBalls G V k H.π ∧
      (∃ (d : Local M (tests V)) (s : Base G d), Bridge k s H) ∧
      ∀ i : J, Has M i →
        Excluded G F h H.P H.T (Selector.decode (Raw.read L i)) ∧
        Rejects.{u,u} h hf pw p hp H.P H.T (Selector.decode (Raw.read L i)) ∧
        Rejects.{u,u+1} h hf pw p hp H.P H.T (Selector.decode (Raw.read L i))

set_option maxHeartbeats 500000 in
theorem miss_name (gch : GCH.{u}) (J : Type u) (sz : #J < 2 ^ K) (L : W.{u}) (q : ℚ) :
    ∀ᶠ M in club, 2 < (q : ℝ) → ∀ G : Generic M C.{u}, ∀ (m : Model G K fixedTheta)
      (sl : Slots M C.{u}) (h : Selector.Closed M) (k : ClosedWords M) (F : Subfield ℝ)
      (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G) (p : F) (hp : 2 < p),
      (q : ℝ) < p.val → Misses G m sl h k hf pw p hp J L := by
  by_cases hq : 2 < (q : ℝ)
  · let b (i : J) := Selector.decode (Raw.read L i)
    obtain ⟨X,A,hx,ne,sep⟩ := separate gch sz b
    obtain ⟨V,l,bv,⟨f⟩,rec⟩ := face_guest A gch hq hx ne
    filter_upwards [excluded A l f hq rec b sep,word_code f,read_balls f,Selector.realize.{u},
      integral_embedding V,algebra_names.{u,u},own (tests V),interpreted.{u},
      diagonalS fun i => has (b i),rejects.{u,u},rejects.{u,u+1}]
      with M no c r z e a o it w small big _ G m sl h k F hf pw p hp lt
    obtain ⟨own',law⟩ := c G h
    have code := raise hq lt.le law
    obtain ⟨H⟩ := z G h F hf pw p hp _ own' code
    have balls := r G h k _ _ H.form
    have interp := it G _ o (base V).1
    obtain ⟨d,s,_⟩ := id interp
    refine ⟨V,q,f,hq,lt,bv,o,interp,own',code,H,
      a G m sl F hf h _ own' H.E H.π H.P H.T H.form H.desc,balls,
      ⟨d,s,e G h k F hf pw p hp _ own' H balls d s⟩,fun i hi => ?_⟩
    have n := no G h F _ H.π H.P H.T H.form H.desc H.complete i hi
    exact ⟨n,small G h F hf pw p hp _ _ _ _ (w _ hi) n,big G h F hf pw p hp _ _ _ _ (w _ hi) n⟩
  · exact Eventually.of_forall fun _ k => (hq k).elim

def ShortNames (G : Generic M C.{u}) (m : Model G K fixedTheta) (sl : Slots M C.{u})
    (h : Selector.Closed M) (k : ClosedWords M)
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G) (p : F) (hp : 2 < p) :=
  ∀ j : Places.{u}, Has M j → ∀ L : W.{u}, Own M L →
    Misses G m sl h k hf pw p hp j.toOrd.val.ToType L

theorem short_names (gch : GCH.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ (m : Model G K fixedTheta)
      (sl : Slots M C.{u}) (h : Selector.Closed M) (k : ClosedWords M) (F : Subfield ℝ)
      (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G) (p : F) (hp : 2 < p),
      ShortNames G m sl h k hf pw p hp := by
  have lo (j : Places.{u}) : #j.toOrd.val.ToType < 2 ^ K := by
    rw [mk_toType]
    exact Cardinal.lt_ord.mp j.toOrd.property
  filter_upwards [diagonalS fun j => diagonal fun L => countably (miss_name gch _ (lo j) L)]
    with M n G m sl h k F hf pw p hp j hj L hl
  obtain ⟨q,hq,lt⟩ := exists_rat_btwn ((two_coe F).symm.trans_lt hp : 2 < p.val)
  exact n _ hj _ hl q hq G m sl h k F hf pw p hp lt

end IU1796.WordHost
