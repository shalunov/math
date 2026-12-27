import IU11121ProjectedGround
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

/-- Every nonempty set of entries has an entry certified without using
any of those entries. Quantification is internal to the model. -/
def Built (V : ZFCModel.{0}) (M P r : V.obj) :=
  V.sub r M ∧ (∀ x a b, V.atPair r x a → V.atPair r x b → a = b) ∧
  ∀ S, (∃ z, V.mem z r ∧ V.mem z S) →
    ∃ z t, V.mem z r ∧ V.mem z S ∧ V.sub t r ∧ Disjoint V.toSets t S ∧ V.atPair P z t

def Ready (V : ZFCModel.{0}) (P r x a : V.obj) :=
  ∃ t, V.sub t r ∧ V.atPair P (V.ordered x a) t

def Saturated (V : ZFCModel.{0}) (M P r : V.obj) :=
  Built V M P r ∧ ∀ x a, V.atPair M x a → Ready V P r x a → ∃ b, V.atPair r x b

theorem Built.row {M P : V.obj} (br : Built V M P r) (row : V.atPair r x a) :
    Ready V P r x a := by
  obtain ⟨z,t,_,hz,sub,_,m⟩ := br.2.2 (V.singleton (V.ordered x a))
    ⟨_,row,(Forcing.singleton_iff V.laws _ _).mpr rfl⟩
  rw [(Forcing.singleton_iff V.laws _ _).mp hz] at m
  exact ⟨t,sub,m⟩

theorem Built.extend {M P : V.obj} (br : Built V M P r) (xa : V.atPair M x a)
    (unused : ¬ ∃ b, V.atPair r x b) (ready : Ready V P r x a) :
    Built V M P (V.adjoin r (V.ordered x a)) := by
  have enlarge : V.sub r (V.adjoin r (V.ordered x a)) :=
    fun z m => (V.adjoin_iff _ _ _).mpr (.inl m)
  refine ⟨fun z m => ((V.adjoin_iff _ _ _).mp m).elim (br.1 z) (fun e => e.symm ▸ xa),?_,?_⟩
  · intro y b c hb hc
    rcases (V.adjoin_iff _ _ _).mp hb with l|l <;>
      rcases (V.adjoin_iff _ _ _).mp hc with h|h
    · exact br.2.1 y b c l h
    · obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) h
      exact (unused ⟨_,l⟩).elim
    · obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l
      exact (unused ⟨_,h⟩).elim
    exact (ordered_inj (M := V) (l.trans h.symm)).2
  rintro S ⟨z,m,hz⟩
  by_cases old : ∃ w, V.mem w r ∧ V.mem w S
  · obtain ⟨w,t,mw,hw,sub,dis,ev⟩ := br.2.2 S old
    exact ⟨w,t,enlarge _ mw,hw,join_sub (V := V) sub enlarge,dis,ev⟩
  obtain ⟨t,sub,ev⟩ := ready
  have eq := ((V.adjoin_iff _ _ _).mp m).resolve_left (fun u => old ⟨_,u,hz⟩)
  exact ⟨z,t,m,hz,join_sub (V := V) sub enlarge,
    fun w u v => old ⟨w,sub _ u,v⟩,eq.symm ▸ ev⟩

theorem saturate (V : ZFCModel.{0}) (M P : V.obj) : ∃ r, Saturated V M P r := by
  obtain ⟨D,hd⟩ := V.cut (V.power M) (push M (V.env P))
    (fun z => Built V (z 1) (z 2) (z 0)) (by unfold Built Disjoint; sets16410)
  have iff (r) : V.mem r D ↔ Built V M P r :=
    (hd r).trans ⟨And.right,fun h => ⟨(V.laws.power_spec _ _).mpr h.1,h⟩⟩
  have lo (a) : V.sub V.empty a := fun _ h => (V.laws.empty_spec _ h).elim
  have nil := (iff V.empty).mpr ⟨lo _,fun _ _ _ h => (V.laws.empty_spec _ h).elim,
    fun _ ⟨_,h,_⟩ => (V.laws.empty_spec _ h).elim⟩
  obtain ⟨r,mr,mx⟩ := maximal (V := V) nil (fun _ _ => lo _) (by
    intro c sub line _
    have stage := fun u h => (iff _).mp (sub u h)
    have sup := sup_rule V c
    refine (iff _).mpr ⟨sup_le sup (fun u h => (stage u h).1),?_,?_⟩
    · intro x a b ha hb
      obtain ⟨u,hu,au⟩ := (sup _).mp ha
      obtain ⟨v,hv,bv⟩ := (sup _).mp hb
      rcases line _ _ hu hv with uv|vu
      · exact (stage _ hv).2.1 _ _ _ (uv _ au) bv
      exact (stage _ hu).2.1 _ _ _ au (vu _ bv)
    rintro S ⟨z,mz,hz⟩
    obtain ⟨u,hu,zu⟩ := (sup _).mp mz
    obtain ⟨w,t,mw,hw,st,ds,ev⟩ := (stage _ hu).2.2 S ⟨_,zu,hz⟩
    exact ⟨w,t,le_sup sup hu _ mw,hw,join_sub (V := V) st (le_sup sup hu),ds,ev⟩)
  have br := (iff r).mp mr
  refine ⟨r,br,?_⟩
  intro x a xa rd
  by_contra no
  have eq := mx _ ((iff _).mpr (br.extend xa no rd))
    (fun _ m => (V.adjoin_iff _ _ _).mpr (.inl m))
  exact no ⟨a,eq ▸ (V.adjoin_iff r (V.ordered x a) _).mpr (.inr rfl)⟩

end
end IU11121.Spectra.Recursive
