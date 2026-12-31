import CohenInternal.TailOpen
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Reading Listing.Lottery Listing.Lottery.Shift

open Representation (indexed)

theorem OnlyC.accepted_mixed (v : OnlyC W n) (l : EndsCL W n U) (b : FitsBox (hi e) n T)
    (a : InCyl G (look (hi e) n))
    (c : Majority (look (hi e) (S n))
      (fun R => Hits p (graph (join (join (bank A T n n) G) R)) e)) :
    Accepted U (S (S n)) p e A := by
  obtain ⟨s,h,g⟩ := compile_gates U (S (S n)) p
  obtain ⟨H,u,y⟩ := section_exists h g e
  let q := indexed (look s (S n))
  have r : SectionList U (S n) q e H := by
    refine ⟨fun B => (y _ _).trans (run_spec _ _ _),fun i t => u.2 i (IU823FO.trans t (next _))⟩
  have z : Hits q (graph (join (bank A T n n) G)) e := by
    rw [← run_spec]
    apply ((g (S n) (next _)).measure l.2.2 _ _).mpr
    exact c.mono (fun _ t => (h _ _).mpr t)
  obtain ⟨K,d,f⟩ := v.accepted l b a z
  exact ⟨H,u,(sections_unique d r _).mp f⟩

theorem single_bin_pass (ad : AD M) (den : Density M) {r d : Op M}
    (l : ReverseTable (indexed (hi (hi (hi e)))) p)
    (f : MixForward A n e p r)
    (y : Relative99 (MixEscape A n e r d j T G) i) (u : N M) :
    ∃ Z k, Output (lo e) (join (bank A T n n) G) Z ∧
      ∀ m, k ≤ m → ∀ t, lo t = m → (∀ w, Mask (hi t) w ↔ w = Cyl Z m) →
      Majority i (fun R =>
        Hits r (graph (join (join (bank A T n n) G) R)) (cp (cp j t) u)) := by
  obtain ⟨_,⟨Z,_,_,a,_⟩,_⟩ := y.witness
  obtain ⟨k,Q,h,g⟩ := one_bin ad den (d:=d) l f a j u (S (S (lo i)))
  exact ⟨Z,k,a,fun m v t z b => y.off h (g m v t z b)⟩

theorem all_category_mixed (ad : AD M) (den : Density M) (A : Real M) (v : OnlyC W n) :
    MixFull A W n := by
  apply byContradiction;intro g
  obtain ⟨U,l,e,p,r,d,h,f,_,j,w,m,q⟩ := constrained_mixed ad den g
  obtain ⟨T,b,u⟩ := m.witness
  obtain ⟨G,a,y⟩ := u.witness
  obtain ⟨Z,k,_,z⟩ := single_bin_pass ad den h f y w
  obtain ⟨t,c,o⟩ := singleton_mask Z k
  apply q
  refine ⟨t,v.accepted_mixed (T:=T) (G:=G) l ?_ ?_ ?_⟩
  · rwa [hi_cp]
  · rwa [hi_cp]
  rw [hi_cp]
  exact z _ (refl _) t c o

theorem all_category_weak (ad : AD M) (den : Density M) (A : Real M) (v : OnlyC W n) :
    Full W n (fun T => ∃ D : Real M, Dense D ∧ ∀ G, AllOpen D G → ∀ r,
      WeakThree (join (bank A T n n) G) r → Mixed A (bank A T n n) G r) :=
  (mixed_word_weak ad A W n).mp (all_category_mixed ad den A v)

end CohenWords.Internal
