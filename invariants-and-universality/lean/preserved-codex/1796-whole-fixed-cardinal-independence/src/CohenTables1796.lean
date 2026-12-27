import MissedColours1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- Simultaneous internal choice, bounded by the actual set of finite rows. -/
theorem simultaneous_ranks (d : Domination M) :
    ∃ T, ∀ n, M.mem n M.omega →
      M.atPair T n (M.app T n) ∧ Ranked M M.K M.omegaOne n (M.app T n) ∧
      ∀ e, M.atPair T n e → M.app T n = e := by
  obtain ⟨S,w⟩ := rows_exist M M.K
  obtain ⟨P,p⟩ := M.cartesian S M.omegaOne
  obtain ⟨r,h⟩ := M.relate M.omega (M.power P) (push M.K (M.env M.omegaOne))
    (fun s => Ranked M (s 2) (s 3) (s 0) (s 1)) (by apply ranked_formula)
  change M.Rel M.omega (M.power P) r (Ranked M M.K M.omegaOne) at h
  obtain ⟨T,g,t⟩ := ZFCModel.select h (fun n hn => by
    obtain ⟨E,hE⟩ := all_ranks d _ hn
    refine ⟨E,(M.laws.power_spec _ _).mpr ?_,hE⟩
    intro e he
    obtain ⟨l,b,rfl,⟨m,_⟩,hb⟩ := hE.2.1 _ he
    exact prod_hit p ((w _).mpr ⟨_,hn,m⟩) hb)
  exact ⟨T,fun n hn => ⟨(g.2 _ hn).2,t _ hn,fun _ s => map_at g s⟩⟩

/-- This property quantifies over arbitrary internal decoders. Its row
    table is fixed before choosing any decoder. Colours are genuine
    subsets of omega. -/
def MissingTables (M : ZFCModel.{0}) :=
  ∃ T, (∀ n, M.mem n M.omega →
      M.atPair T n (M.app T n) ∧ Ranked M M.K M.omegaOne n (M.app T n) ∧
      ∀ e, M.atPair T n e → M.app T n = e) ∧
    ∀ R, Decoder M R → ∃ U, M.Map U M.omegaOne (M.power M.omega) ∧
      ∀ n, M.mem n M.omega → ∀ f, M.Map f M.K M.K →
        ∃ r b, M.atPair (M.app T n) r b ∧ ∀ t, M.Map t n M.K →
          (∀ i, M.mem i n → M.app t i = M.app f (M.app r i)) → ¬ M.atPair R t (M.app U b)

theorem cohen_tables (E : CohenExtension.{0}) (raw : E.relationNames) (pr : E.Preserves) :
    ShortOrFull E.extension ∧ MissingTables E.extension := by
  obtain ⟨T,h⟩ := simultaneous_ranks (cohen_domination E raw pr)
  refine ⟨list_dichotomy E raw pr,T,h,?_⟩
  intro R d
  obtain ⟨W,U,e⟩ := avoid_decoder (extension_continuum E) d
  exact ⟨U,e.colours,fun n hn _ f => e.unread (h n hn).2.1 hn f⟩

end IU1796.Lower
