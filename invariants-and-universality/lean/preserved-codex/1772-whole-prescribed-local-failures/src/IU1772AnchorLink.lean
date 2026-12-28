import IU1772AnchorChannels
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Anchor
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem channel_read (W : Space M) (B : GroundZF M) (P Q : InternalForcing M)
    (ht : t ∈ M) (k : K ∈ A) (N : Code P)
    (eq : N.raw = fiber R Y K) (l : heights P B ht N = fiber X Z N.raw)
    (u : a ∈ prod t t) (v : p ∈ (together W P Q).carrier) :
    pair K (pair a p) ∈ channel M X R Y Z (together W P Q).carrier A n t ↔
      pair a p ∈ lifted W P Q n t (heights P B ht N) := by
  have am := W.down (W.prod ht ht) u
  have pm := W.down (together W P Q).carrier_mem v
  obtain ⟨b,bp,f,_,rfl⟩ := mem_prod.mp v
  rw [channel,rel_pair,and_iff_right k,and_iff_right (pair_mem_prod.mpr ⟨u,v⟩),
    split_iff,and_iff_right am,and_iff_right pm,lifted,pull,rel_pair,
    and_iff_right u,and_iff_right v]
  constructor
  · rintro ⟨i,_,m,j,_,q,b',bm,f',fm,e,g⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    have d := m.trans eq.symm
    rw [d] at q
    have d := q.trans l.symm
    rw [d] at g
    exact ⟨_,bm,_,fm,rfl,rel_pair.mpr ⟨u,bp,g⟩⟩
  · rintro ⟨b',bm,f',fm,e,g⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨_,N.inside,eq,_,(heights_read P B ht N).1,l,_,bm,_,fm,rfl,(rel_pair.mp g).2.2⟩

theorem channels (B : GroundZF M) (W : Space M) (h : Hyp M D L) (ip : Indexed M P.carrier)
    (Q : InternalForcing M) (om : O ∈ M) (o : Digits O) (cm : C ∈ M)
    (hn : n ∈ M) (ht : t ∈ M) (em : e ∈ M) (am : A ∈ M)
    (ic : Indexed M χ) (oc : OrdinalSet χ) (U T : Code P)
    (name : ∀ G : Set P.Conditions, Generic P G → U.get G = sectionH (extension P G) χ) :
    ∃ R ∈ M, ∃ Y ∈ M, ∃ H ∈ M, ∀ j ∈ e, ∀ X ∈ A, ∃ N : Code P,
      N.raw = fiber R Y (pair j X) ∧ N.raw ⊆ R ∧
      (∀ a ∈ prod t t, ∀ p ∈ (together W P Q).carrier,
        pair (pair j X) (pair a p) ∈ H ↔ pair a p ∈ lifted W P Q n t (heights P B ht N)) ∧
      ∀ G : Set P.Conditions, Generic P G →
        (∃ F ∈ U.get G, Quality (extension P G) O C n t (U.get G) X (T.get G) j F) →
          N.get G ∈ U.get G ∧ Quality (extension P G) O C n t (U.get G) X (T.get G) j (N.get G) := by
  obtain ⟨R,rm,Y,ym,k⟩ := chain_table B h ip om o cm hn ht em am ic oc U T name
  obtain ⟨V,r⟩ := W.power rm
  obtain ⟨Z,zm,l⟩ := trace_grid P B ht r.1
  refine ⟨_,rm,_,ym,_,channel_mem W (W.prod (W.prod ht ht) P.carrier_mem) rm ym zm
    (together W P Q).carrier_mem (W.prod em am) hn ht,?_⟩
  intro j je X x
  obtain ⟨N,q,s,b⟩ := k _ je _ x
  have v := l N ((r.2 _).mpr ⟨N.inside,s⟩)
  exact ⟨N,q,s,fun _ u _ p => channel_read W B P Q ht (pair_mem_prod.mpr ⟨je,x⟩) N q v u p,b⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Anchor
end
