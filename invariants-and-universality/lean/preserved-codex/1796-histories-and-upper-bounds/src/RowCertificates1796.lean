import RestoreSlot1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {S T A V F N R w C z i r f : M.obj}

def Certified (M : ZFCModel.{0}) (X V F N w S C : M.obj) :=
  ∃ r f, M.Map r M.K X ∧ Naming M F N r f ∧ Good M V S w f r C

def CertTable (M : ZFCModel.{0}) (X V F N A w R : M.obj) :=
  ∀ S C, M.sub S A → M.mem C F → (M.atPair R S C ↔ Certified M X V F N w S C)

theorem certificate_table (M : ZFCModel.{0}) (X V F N A w : M.obj) :
    ∃ R, CertTable M X V F N A w R := by
  obtain ⟨R,l⟩ := M.relate (M.power A) F
    (push M.K (push X (push N (push M.omega (push F (push V (M.env w)))))))
    (fun s => ∃ r f, M.Map r (s 2) (s 3) ∧ M.Map f (s 2) (s 4) ∧
      (∀ i z, M.atPair f i z → Label M (s 5) (s 6) r i z) ∧
      Good M (s 7) (s 0) (s 8) f r (s 1))
    (by unfold Label TraceAt Holds Subst Good Fits Same Spot; sets16410)
  change M.Rel (M.power A) F R (fun S C => ∃ r f, M.Map r M.K X ∧ M.Map f M.K N ∧
    (∀ i z, M.atPair f i z → Label M M.omega F r i z) ∧ Good M V S w f r C) at l
  refine ⟨R,fun S C h c => (l.2 _ _ ((M.laws.power_spec _ _).mpr h) c).trans ?_⟩
  constructor
  · rintro ⟨r,f,m,b,p,u⟩
    exact ⟨r,f,m,⟨b,fun _ hi => p _ _ (b.2 _ hi).2⟩,u⟩
  · rintro ⟨r,f,m,n,u⟩
    refine ⟨r,f,m,n.1,?_,u⟩
    intro i z p
    rw [← map_at n.1 p]
    exact n.2 _ (pair_domain n.1 p).1

theorem Certified.special (h : Certified M X V F N w S C)
    (cal : Calculus M X V F) (hc : M.mem C F)
    (mw : M.Map w A M.omega) (inj : M.InjOn w A) (sub : M.sub S A)
    (del : Removed M S z T) (no : ¬Certified M X V F N w T C)
    (mr : M.Map r M.K X) (nf : Naming M F N r f)
    (hi : M.mem i M.K) (e : M.app f i = z) (top : MaxLevel M S i) :
    Good M V S w f r C := by
  obtain ⟨q,g,mq,ng,a⟩ := h
  by_cases seen : ∃ j, M.atPair g j z
  · obtain ⟨j,p⟩ := seen
    have l := nf.2 _ hi
    rw [e] at l
    have b := ng.2 _ (pair_domain ng.1 p).1
    rw [map_at ng.1 p] at b
    obtain rfl := l.level b
    exact a.move cal hc mq mr ng nf mw inj sub hi ((map_at ng.1 p).trans e.symm) top
  · exact (no ⟨q,g,mq,ng,a.drop del seen⟩).elim

theorem finite_insert {B U : M.obj} (b : FiniteSet M B) : FiniteSet M (M.adjoin B U) := by
  by_cases e : M.mem U B
  · apply finite_sub _ b
    exact fun _ h => ((M.adjoin_iff _ _ _).mp h).elim id (fun t => t.symm ▸ e)
  · exact finite_adjoin b e

def Satisfiable (M : ZFCModel.{0}) (V F R S : M.obj) :=
  ∀ B, FiniteSet M B → M.sub B F → (∀ C, M.mem C B → M.atPair R S C) →
    ∃ x, M.mem x V ∧ ∀ C, M.mem C B → M.mem x C

theorem satisfy_empty (tab : CertTable M X V F N A w R) (ne : ∃ x, M.mem x V) :
    Satisfiable M V F R M.empty := by
  intro B _ b h
  obtain ⟨x,hx⟩ := ne
  refine ⟨x,hx,?_⟩
  intro C hc
  have sub : M.sub M.empty A := fun _ q => (M.laws.empty_spec _ q).elim
  obtain ⟨_,_,_,_,d⟩ := (tab _ _ sub (b _ hc)).mp (h _ hc)
  apply d.1 x hx
  rintro _ _ _ _ ⟨_,p,_⟩
  exact (M.laws.empty_spec _ p).elim

end IU1796.History
