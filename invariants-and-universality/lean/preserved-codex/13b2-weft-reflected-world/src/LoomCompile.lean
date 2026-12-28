import LoomAssemble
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

theorem success_event (n : Narrow V X Y T L) (m : V.Map f (C V) (C V))
    (e : V.mem i V.omega) (x : V.mem i X) (y : V.mem a V.omega) (v : V.atPair Y i a)
    (p : ∀ j, V.mem j V.omega → V.atPair L i j → Event V (fun t => V.mem j (V.app f t)))
    (π : V.obj) :
    Event V (fun t => ∃ F, V.atPair f t F ∧ Success V V.omega V.empty V.one π T i a F t) := by
  obtain ⟨g,w,z⟩ := assemble m T i a
  have g₀ : BorelMap V g := by
    refine borel_map ⟨w,fun q l => ?_⟩
    exact (channel_event m T i a q fun j h r => p j h (n _ _ _ _ x e y v l h r)).agree
      fun _ h => ((z _ h).2 _ l).symm
  obtain ⟨b,h⟩ := playback V π a
  apply (execution_event g₀ h.1 π).agree
  intro t k
  have r₀ := z _ k
  have s₀ : Column V V.omega π t a (V.app b t) :=
    ⟨(V.laws.power_spec _ _).mp (h.1.1.2 _ k).1,h.2 _ k⟩
  constructor
  · exact fun u => ⟨_,(m.2 _ k).2,_,_,r₀,s₀,u⟩
  rintro ⟨_,p,_,_,v,w,g⟩
  rw [←map_at m p] at v
  rwa [values_unique r₀ v,column_unique s₀ w]

def Machine (V : ZFCModel.{0}) (π X Y T L f : V.obj) :=
  BorelMap V f ∧ ∀ t, V.mem t (C V) →
    Computed V V.omega V.empty V.one π X Y T L t V.omega (V.app f t)

theorem compile (n : Narrow V X Y T L) (w : Ranked V L) (π : V.obj) :
    ∃ f, Machine V π X Y T L f := by
  let u := push V.omega (push V.empty (push V.one (push π (push X (push Y (push T (V.env L)))))))
  obtain ⟨_,j⟩ := V.relate (C V) (C V) u
    (fun z => Computed V (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 0) (z 2) (z 1))
    (by apply computed_def)
  change V.Rel (C V) (C V) _ (fun t => Computed V V.omega V.empty V.one π X Y T L t V.omega) at j
  obtain ⟨f,m,k⟩ := select j fun t _ => by
    obtain ⟨_,l,_⟩ := recursive_total n w π t
    exact ⟨_,(V.laws.power_spec _ _).mpr l.1,l⟩
  refine ⟨f,borel_map (digit_induction w m ?_),k⟩
  intro i y p
  by_cases a : V.mem i X
  · obtain ⟨_,z⟩ := V.relate V.omega (C V) (push f (push i u))
      (fun s => V.atPair (s 9) (s 3) (s 0) → ∃ F, V.atPair (s 2) (s 1) F ∧
        Success V (s 4) (s 5) (s 6) (s 7) (s 10) (s 3) (s 0) F (s 1))
      (by repeat first | apply success_def | apply D.atPair | apply D.imp | apply D.some | apply D.both)
    change V.Rel V.omega (C V) _ (fun r t => V.atPair Y i r → ∃ F, V.atPair f t F ∧
      Success V V.omega V.empty V.one π T i r F t) at z
    have d (r) (b : V.mem r V.omega) : Event V (fun t => V.atPair Y i r → ∃ F, V.atPair f t F ∧
        Success V V.omega V.empty V.one π T i r F t) := by
      by_cases l : V.atPair Y i r
      · exact (constant_event V _).imp (success_event n m y a b l p π)
      exact (constant_event V True).agree fun _ _ => ⟨fun _ c => (l c).elim,fun _ => trivial⟩
    apply (event_all z d).agree
    intro t l
    rw [(k _ l).2.2 _ y]
    unfold Computes
    rw [and_iff_right a]
    exact forall_congr' fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
      ⟨fun ⟨_,h,v⟩ => (map_at m h).symm ▸ v,fun v => ⟨_,(m.2 _ l).2,v⟩⟩
  exact (constant_event V False).agree fun _ l =>
    ⟨False.elim,fun t => a (((k _ l).2.2 _ y).mp t).1⟩

end IU13B2.Dyadic.InternalTree.Loom
