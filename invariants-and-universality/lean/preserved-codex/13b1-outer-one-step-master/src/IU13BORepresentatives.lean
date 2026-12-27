import IU13BOWidth

/-! A dense family need not be an antichain. Select one representative
per occupied stem from a ground set, with no uniqueness assumption. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
variable {a : Assignment} {e : Search.Enum} {v : ℕ → Second} {T Y : Z} {k : ℕ} {s : Stem}
variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
    {K : Set P.Conditions} {F : C → C} {D : Z}

def Represents (Y D : Z) :=
  Y ⊆ D ∧ ∀ b, sndCode b ∈ D → ∃ c, sndCode c ∈ Y ∧ c.s = b.s

theorem Represents.trans {X : Z} (h : Represents X Y) (r : Represents Y D) :
    Represents X D := by
  refine ⟨fun _ m => r.1 (h.1 m),fun b m => ?_⟩
  obtain ⟨c,hc,e⟩ := r.2 b m
  obtain ⟨d,hd,f⟩ := h.2 c hc
  exact ⟨_,hd,f.trans e⟩

def DenseSecond (W : Z) (L : C → C) (D : Z) :=
  ∀ b, Allowed W b → ∃ t, Allowed W t ∧ t.Ext L b ∧ sndCode t ∈ D

theorem Represents.predense {W : Z} (sub : D ⊆ seconds W) (dense : DenseSecond W F D)
    (h : Represents Y D) : Predense W F Y := by
  intro b l
  obtain ⟨t,_,u,m⟩ := dense b l
  obtain ⟨c,hc,e⟩ := h.2 t m
  refine ⟨c,hc,compatible_of l (second_iff.mp (sub (h.1 hc))) ?_⟩
  apply (Second.compatible_iff F b c).mpr
  right
  rw [Search.fits_iff]
  exact (show More c.s b.s ∧ ∀ z ∈ b.H, Fits c.s b.s z (F z) from by
    rw [e]
    exact ⟨⟨u.1,u.2.2.1⟩,fun z hz n lo hi => u.2.2.2 n lo hi z hz⟩)

theorem choose_stems (sep : Separates g.M) (rep : Replaces g.M) (my : Y ∈ g.M)
    {W : Z} (sub : Y ⊆ seconds W) {d : Z} (hd : d ∈ Y) :
    ∃ v : ℕ → Second, seqCode (sndCode ∘ v) ∈ g.M ∧ Represents (range (sndCode ∘ v)) Y := by
  have cv : Params g.M [d,Y,omegaSet] :=
    cons (cons (cons (by simp [Params]) g.U.omega_mem) my) (g.P.down my hd)
  have box := (g.B.checkFragment g.P).prod g.U.omega_mem my
  have cut' : DecisionFormula.Separate g.M (prod omegaSet Y) (fun z =>
      ∃ i ∈ omegaSet, ∃ b ∈ Y, z = pair i b ∧
        (Index g.M i b ∨ b = d ∧ ∀ t ∈ Y, ¬ Index g.M i t)) :=
    cut g.P g.B sep _ cv _ Factor.Form.enumerate_ok box
  obtain ⟨T,mt,t⟩ := cut'
  have total (i) : ∃ z ∈ Y, pair (digit i) z ∈ T := by
    have add (z) (m : z ∈ Y) (r : Index g.M (digit i) z ∨
        z = d ∧ ∀ u ∈ Y, ¬ Index g.M (digit i) u) : pair (digit i) z ∈ T := by
      have l := pair_mem_prod.mpr ⟨mem_omegaSet i,m⟩
      exact (t _ (g.P.down box l)).mpr ⟨l,_,mem_omegaSet _,_,m,rfl,r⟩
    by_cases h : ∃ u ∈ Y, Index g.M (digit i) u
    · obtain ⟨u,m,l⟩ := h
      exact ⟨u,m,add u m (.inl l)⟩
    · exact ⟨d,hd,add d hd (.inr ⟨rfl,fun u m l => h ⟨u,m,l⟩⟩)⟩
  obtain ⟨w,mw,h⟩ := select_mem sep rep my mt total
  have spec (i) : w i ∈ Y ∧ (Index g.M (digit i) (w i) ∨
      w i = d ∧ ∀ u ∈ Y, ¬ Index g.M (digit i) u) := by
    obtain ⟨_,_,_,m,e,l⟩ := ((t _ (g.P.down mt (h i))).mp (h i)).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨m,l⟩
  have get (i) : ∃ c, sndCode c = w i := by
    obtain ⟨c,e⟩ := mem_range.mp (sub (spec i).1)
    exact ⟨_,e⟩
  choose v hv using get
  have eq : sndCode ∘ v = w := funext hv
  refine ⟨v,eq.symm ▸ mw,?_⟩
  rw [eq]
  constructor
  · intro z hz
    obtain ⟨i,rfl⟩ := mem_range.mp hz
    exact (spec i).1
  · intro b m
    let i := number b.s
    refine ⟨v i,mem_range.mpr ⟨i,(hv i).symm⟩,id_inj ?_⟩
    have p : sndCode (v i) ∈ Y := (hv i).symm ▸ (spec i).1
    apply (index_iff g.P (g.P.down my p) _).mp
    rw [hv]
    exact (spec i).2.resolve_right fun l =>
      l.2 _ m ((index_iff g.P (g.P.down my m) _).mpr rfl)

end IU13B.Outer
