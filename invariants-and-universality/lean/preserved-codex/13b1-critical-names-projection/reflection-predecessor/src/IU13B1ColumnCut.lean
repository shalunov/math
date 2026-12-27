import IU13B1ColumnPack
import IU13B1ColumnJoin

/-! Unpack the four lists after a *single* application of the internal
transfinite real bank. All coordinates are indexed by the image of ground
ω₁, regardless of the receiving model's ω₁. -/
namespace IU16410.ZFCModel.Columns13B1
open IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M E : ZFCModel.{u}}
variable {a P L R X Y f Q : M.obj} {G : M.obj → Prop}

def indexed (E : ZFCModel.{u}) (Z f b i t : E.obj) :=
  ∃ k, E.atPair f i k ∧ entry E Z b k t

theorem indexed_def (E : ZFCModel.{u}) (Z f b i t : Nat) :
    E.D (fun s => indexed E (s Z) (s f) (s b) (s i) (s t)) := by
  unfold indexed entry
  int16410

theorem rows_at_image (e : Inclusion M E) {Z : E.obj}
    (hZ : output E (e.j a) (e.j M.omegaOne) E.omega Z)
    (hf : M.Map f M.omegaOne M.omegaOne) :
    ∃ U, output E (e.j a) (e.j M.omegaOne) E.omega U ∧
      ∀ b i, M.mem b a → M.mem i M.omegaOne →
        row E U (e.j b) (e.j i) = row E Z (e.j b) (e.j (M.app f i)) := by
  obtain ⟨S,hS⟩ := E.map_space (e.j M.omegaOne) (E.power E.omega)
  obtain ⟨D,hD⟩ := E.relate (e.j a) S (push Z (E.env (e.j f)))
    (fun s => ∀ i t, E.atPair (s 1) i t → indexed E (s 2) (s 3) (s 0) i t)
    (by
      apply D.every
      apply D.every
      apply D.imp
      · apply D.atPair
      apply indexed_def)
  change E.Rel _ _ D (fun b r => ∀ i t, E.atPair r i t → indexed E Z (e.j f) b i t) at hD
  obtain ⟨U,u,t⟩ := select hD (fun b hb => by
    obtain ⟨d,hd⟩ := E.relate (e.j M.omegaOne) (E.power E.omega) (push Z (push (e.j f) (E.env b)))
      (fun s => indexed E (s 2) (s 3) (s 4) (s 0) (s 1)) (by apply indexed_def)
    change E.Rel _ _ d (indexed E Z (e.j f) b) at hd
    obtain ⟨w,hw,l⟩ := select hd (fun i hi => by
      obtain ⟨n,hn,rfl⟩ := (e.members _ _).mp hi
      obtain ⟨m,p⟩ := hf.2 _ hn
      have v := (e.mem _ _).mpr m
      exact ⟨_,row_real hZ hb v,_,(e.graph _ _ _).mpr p,(entry_iff hZ).mpr ⟨hb,v,rfl⟩⟩)
    refine ⟨_,(hS _).mpr hw,?_⟩
    intro i t k
    rw [← map_at hw k]
    exact l _ (pair_domain hw k).1)
  refine ⟨U,⟨_,hS,u⟩,?_⟩
  intro b i hb hi
  have bm := (e.mem _ _).mpr hb
  have im := (e.mem _ _).mpr hi
  have v := (hS _).mp (u.2 _ bm).1
  obtain ⟨k,p,q⟩ := t _ bm _ _ (v.2 _ im).2
  obtain ⟨w,fw,eq⟩ := (e.members _ _).mp p
  obtain ⟨l,hl,eq'⟩ := hf.1 _ fw
  rw [eq',e.ordered] at eq
  obtain ⟨a',b'⟩ := ordered_inj (M := E) eq
  have h := e.inj _ _ a'
  subst l k
  exact ((entry_iff hZ).mp q).2.2.symm

theorem unpack_at (ha : M.mem a M.omegaTwo) (hg : Meets M P L G)
    (hf : M.Map f M.omegaOne M.omegaOne) (t : readsAt M P L R X f)
    (h : atStage M R Q a G) : atStage M X Q a G := by
  intro E e H trace
  obtain ⟨Z,z,v⟩ := h E e H trace
  obtain ⟨U,u,l⟩ := rows_at_image e z hf
  refine ⟨U,u,?_⟩
  intro b hb i hi n hn
  change E.mem _ (row E U _ _) ↔ _
  rw [l _ _ hb hi]
  exact (v _ hb _ (hf.2 _ hi).1 _ hn).trans
    (t G hg b i n (M.laws.omegaTwo_spec.1.1.1 _ ha _ hb) hi hn)

variable {K U A B C D T : M.obj}

def together (M : ZFCModel.{u}) (X Y K U Q a : M.obj) (G : M.obj → Prop) :=
  atStage M X Q a G ∧ atStage M Y Q a G ∧ atStage M K Q a G ∧ atStage M U Q a G

/-- Pack the two coordinates, the corresponding section code and the truth
indicator before choosing any ground club or receiving generic. -/
theorem four_names (P L : M.obj) (mx : M.Map X M.omegaTwo A)
    (my : M.Map Y M.omegaTwo B) (mk : M.Map K M.omegaTwo C) (mu : M.Map U M.omegaTwo D) :
    ∃ N V, M.Map N M.omegaTwo V ∧
      ∀ a Q, M.mem a M.omegaTwo → ∀ G, Meets M P L G →
        atStage M N Q a G → together M X Y K U Q a G := by
  obtain ⟨f,g,hf,hg,fi,gi,dis⟩ := split_indices M
  obtain ⟨R₀,S₀,m₀,tX,tY⟩ := pack_names P L mx my hf hg fi gi dis
  obtain ⟨R₁,S₁,m₁,tK,tU⟩ := pack_names P L mk mu hf hg fi gi dis
  obtain ⟨N,V,hN,t₀,t₁⟩ := pack_names P L m₀ m₁ hf hg fi gi dis
  refine ⟨N,V,hN,?_⟩
  intro a Q ha G hG z
  have z₀ := unpack_at ha hG hf t₀ z
  have z₁ := unpack_at ha hG hg t₁ z
  exact ⟨unpack_at ha hG hf tX z₀,unpack_at ha hG hg tY z₀,
    unpack_at ha hG hf tK z₁,unpack_at ha hG hg tU z₁⟩

/-- The public bank yields an internal system with a uniform bound V.
For pressing down one needs every cut closed under V. At each such cut
the same system truncates and decodes through the single projected filter. -/
theorem simultaneous_closed {O : M.obj} (it : Iteration M P L T O)
    (hc : Bank13B2.chain M P L) (mx : M.Map X M.omegaTwo A) (my : M.Map Y M.omegaTwo B)
    (mk : M.Map K M.omegaTwo C) (mu : M.Map U M.omegaTwo D) :
    ∃ V, M.Map V M.omegaTwo M.omegaTwo ∧
      ∀ a Q, M.mem a M.omegaTwo → closedUnder M V a → Cut M P a Q →
        ∀ G, Meets M P L G →
          Meets M Q L (fun p => G p ∧ M.mem p Q) ∧ together M X Y K U Q a G := by
  obtain ⟨N,W,hN,s⟩ := four_names P L mx my mk mu
  obtain ⟨I,F,Y',V,hI,hF,v,sys,_⟩ := internal_transfinite_real_bank it hc hN
  refine ⟨V,v,?_⟩
  intro a Q ha cl q G hg
  obtain ⟨R,r,d⟩ := cut_names hF v sys ha cl q
  have projected := project it.projections ha q hg
  refine ⟨projected,s _ _ ha G hg ?_⟩
  intro E e H trace
  obtain ⟨Z,z,t⟩ := evaluate_cut r hI e H
  rw [e.natural] at z
  refine ⟨Z,z,?_⟩
  intro b hb i hi n hn
  have bit := read_cut it.orderOn r (fun x hx => (d x hx).2) hg _ hb _
    ((hI _).mpr ⟨i,n,hi,hn,rfl⟩)
  apply (t b hb i hi n hn).trans
  apply Iff.trans _ bit.symm
  exact ⟨fun ⟨p,⟨u,w⟩,k⟩ => ⟨p,⟨(trace p w).mp u,w⟩,k⟩,
    fun ⟨p,⟨u,w⟩,k⟩ => ⟨p,⟨(trace p w).mpr u,w⟩,k⟩⟩

end IU16410.ZFCModel.Columns13B1
