import Effective224
import IU222ZeroOne
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
open IU224 (Action Preserves Layout UF Witness orbits)

theorem layout_exists (c : CountableIn M I) : ∃ e, Layout M I e := by
  obtain ⟨e,h,q⟩ := c
  have u : ArrayOf M I (read M e) (array M I (read M e)) := array_spec (by fo)
  refine ⟨_,IU224.numbered (t:=array M I (read M e)) ⟨⟨fun i a => ?_,fun z => ?_⟩,?_⟩⟩
  · rw [array_read u a]
    exact h i a
  · exact (u z).trans (exists_congr fun i => and_congr_right fun a => by rw [array_read u a])
  intro i j a b p
  rw [array_read u a,array_read u b] at p
  exact q _ _ a b p

theorem orbit_ultrafilter (ad : AD M) (ci : CountableIn M I)
    (ha : IU222FO.Rows M I a) (G : M.obj) :
    UF M (orbits M I G) (law M I G a) := by
  have z : ZeroOne M := zero_one_of_ad M ad
  have m := fair_facts_of_ad M ad
  have sub : ∀ B, M.mem B (law M I G a) → M.sub B (orbits M I G) :=
    fun B h => ((law_mem _ _ _ _).mp h).1
  refine ⟨sub,(law_mem _ _ _ _).mpr ⟨fun _ h => h,
    typical_all fun _ h => sample_valid ha h G⟩,?_,?_,?_,?_⟩
  · intro h
    obtain ⟨_,_,t⟩ := IU222FO.realize m ci ((law_mem _ _ _ _).mp h).2
    exact M.empty_spec _ t
  · intro B C hb l t
    exact (law_mem _ _ _ _).mpr ⟨t,((law_mem _ _ _ _).mp hb).2.imp fun _ _ => l _⟩
  · intro B C hb hc
    have eq := IU224.on_iff B (p:=fun t => M.mem t C) (by fo)
    exact (law_mem _ _ _ _).mpr ⟨fun t ht => sub B hb _ ((eq t).mp ht).1,
      (typical_pair ((law_mem _ _ _ _).mp hb).2 ((law_mem _ _ _ _).mp hc).2).imp
        fun _ _ => (eq _).mpr⟩
  intro B l
  have eq := IU224.on_iff (orbits M I G) (p:=fun t => ¬M.mem t B) (by fo)
  constructor
  · intro h b
    obtain ⟨_,_,u,v⟩ := IU222FO.realize m ci
      (typical_pair ((law_mem _ _ _ _).mp h).2 ((law_mem _ _ _ _).mp b).2)
    exact ((eq _).mp u).2 v
  intro h
  rcases decide_orbit z ci ha G B with v|v
  · exact (h ((law_mem _ _ _ _).mpr ⟨l,v⟩)).elim
  exact (law_mem _ _ _ _).mpr ⟨fun t ht => ((eq _).mp ht).1,
    v.imp fun _ hr t => (eq _).mpr ⟨sample_valid ha hr G,t⟩⟩

/-- Quotient pushforward with no chosen flattening of the two products. -/
def OrbitRK (M : Model.{u}) (I G a J H b T U : M.obj) :=
  ∃ f, M.mem f (Witness M I G J H T) ∧ Transport M I G a J H b T U f

theorem orbit_iff (ad : AD M) (ci : CountableIn M I) (cj : CountableIn M J)
    (li : Layout M I e) (lj : Layout M J d) :
    OrbitRK M I G a J H b T U ↔ IU224.RK M I G a e J H b d T U :=
  exists_congr fun _ => and_congr_right fun _ =>
    transport_iff ad (zero_one_of_ad M ad) ci cj li lj

end Joined224
