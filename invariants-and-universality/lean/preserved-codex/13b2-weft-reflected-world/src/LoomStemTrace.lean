import LoomTrace
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

def StemTrace (M : Presentation (tripleOrder W)) (P Q F b f x : V.obj) :=
  (∃ g, Registers V f M.carrier b g) ∧
  ∀ {G}, ∀ z : Generic (tripleOrder W) G, V.ordered (V.sUnion F) x ∈ G →
    let E := extension M z
    let j := checkInclusion M z
    ∃ i : Inclusion (Ext (factor_first z)) E, (∀ u, i.j (ck (factor_first z) u) = j.j u) ∧
      ∃ l t, FromStems i (secondFilter z) l ∧ E.mem t (C E) ∧ Captures E (j.j f) l t ∧
      (∃ g, Registers E (j.j f) (j.j M.carrier) (j.j b) g) ∧
      ∀ g, Registers E (j.j f) (j.j M.carrier) (j.j b) g →
        Recovers j b P Q F (OnSecond V Q (factor_first z) (secondFilter z)) (E.app g t)

theorem stem_trace (M : Presentation (tripleOrder W)) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (g : FirstMaster V U X P p F f (V.sUnion F))
    (m : V.Map b V.omega U) (o : V.Onto b V.omega U)
    (h : Numbering V B k) (x : V.obj) : StemTrace M P Q F b k x := by
  refine ⟨register m (openings M _),?_⟩
  intro G z y E j
  have visible : Visible j (filterObj M z) G := filter_mem M z
  obtain ⟨i,d,l,t,l₀,t₀,c,a⟩ := factor_read M z (factor_tower W z visible) (h.up j)
  have v := lift_map j m
  rw [j.natural] at v
  exact ⟨_,d,_,_,l₀,t₀,c,register v (old_openings M j _),fun _ q =>
    from_register r w g z (projects z y) o (register_transport m q t₀ a)⟩

end IU13B2.Dyadic.InternalTree.Loom
