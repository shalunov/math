import IU11122SignedChart

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

theorem cantor_closed (V : ZFCModel.{0}) : PrefixClosed V (V.power V.omega) :=
  ⟨fun _ m => m,fun _ s _ => (V.laws.power_spec _ _).mpr s⟩

theorem bit_fiber (V : ZFCModel.{0}) (i : V.obj) :
    ∃ U, PrefixClosed V U ∧ ∀ a, V.mem a U ↔ V.mem a (V.power V.omega) ∧ V.mem i a := by
  obtain ⟨U,hu⟩ := V.cut (V.power V.omega) (V.env i) (fun s => V.mem (s 1) (s 0)) (D.atom V 1 0)
  refine ⟨U,⟨fun _ m => ((hu _).mp m).1,?_⟩,hu⟩
  intro a sa ext
  obtain ⟨b,mb,_⟩ := ext _ V.laws.infinity.1.1
  obtain ⟨m,h⟩ := (hu _).mp mb
  have mi := (V.laws.power_spec _ _).mp m _ h
  obtain ⟨c,mc,eq⟩ := ext _ (V.laws.infinity.1.2 _ mi)
  exact (hu _).mpr ⟨(V.laws.power_spec _ _).mpr sa,
    (eq i ((V.mem_succ _ _).mpr (.inr rfl))).mpr ((hu _).mp mc).2⟩

def InvertChart (V : ZFCModel.{0}) (S E H : V.obj) :=
  V.Map H S (V.power V.omega) ∧
  (∀ a, V.sub a V.omega → V.app H (V.app E a) = a) ∧
  ∀ x, V.mem x S → (¬ ∃ a, V.mem a (V.power V.omega) ∧ V.app E a = x) → V.app H x = V.empty

theorem invert_chart (ch : SignedChart V d S E) : ∃ H, InvertChart V S E H := by
  obtain ⟨r,hr⟩ := V.relate S (V.power V.omega) (push E (V.env V.empty))
    (fun s => V.atPair (s 2) (s 1) (s 0) ∨ (s 1 = s 3 ∧ ¬ ∃ t, V.atPair (s 2) t (s 0)))
    (by int16410)
  have m := ch.1
  obtain ⟨H,mh,sel⟩ := select hr (by
    intro x _
    by_cases ex : ∃ t, V.atPair E t x
    · obtain ⟨t,e⟩ := ex
      exact ⟨t,(pair_domain m e).1,.inl e⟩
    exact ⟨V.empty,(V.laws.power_spec _ _).mpr (fun _ h => (V.laws.empty_spec _ h).elim),
      .inr ⟨rfl,ex⟩⟩)
  refine ⟨H,mh,?_,?_⟩
  · intro a sa
    have ma := (V.laws.power_spec _ _).mpr sa
    have h := m.2 _ ma
    have e := (sel _ h.1).resolve_right (fun t => t.2 ⟨_,h.2⟩)
    exact signed_chart_inj ch _ _ (mh.2 _ h.1).1 ma (map_at m e)
  intro x mx no
  exact ((sel x mx).resolve_left (fun e => no ⟨_,(pair_domain m e).1,map_at m e⟩)).1

theorem decoded_bit (inv : InvertChart V S E H)
    (mx : V.mem x S) :
    V.mem i (V.app H x) ↔ ∃ a, V.mem a (V.power V.omega) ∧ V.mem i a ∧ V.app E a = x := by
  constructor
  · intro m
    by_cases ex : ∃ a, V.mem a (V.power V.omega) ∧ V.app E a = x
    · obtain ⟨a,ma,rfl⟩ := ex
      rw [inv.2.1 a ((V.laws.power_spec _ _).mp ma)] at m
      exact ⟨a,ma,m,rfl⟩
    rw [inv.2.2 x mx ex] at m
    exact (V.laws.empty_spec _ m).elim
  rintro ⟨a,ma,m,rfl⟩
  rw [inv.2.1 a ((V.laws.power_spec _ _).mp ma)]
  exact m

theorem decoder_meas (ch : SignedChart V d S E) (inv : InvertChart V S E H)
    (rb : Rays V (V.power V.omega) b) (rc : Rays V S c) : Meas V.toSets S c (V.power V.omega) b H := by
  refine ray_meas rc.1 rb inv.1 ?_
  intro i
  obtain ⟨U,closed,hu⟩ := bit_fiber V i
  refine obs_congr (obs_chart_image ch rc closed) ?_
  intro x mx
  rw [decoded_bit inv mx]
  exact exists_congr fun a => by rw [hu,and_assoc]

def RealChart (V : ZFCModel.{0}) (d S b c E H : V.obj) :=
  SignedChart V d S E ∧ InvertChart V S E H ∧
  Rays V (V.power V.omega) b ∧ Rays V S c ∧
  Meas V.toSets (V.power V.omega) b S c E ∧ Meas V.toSets S c (V.power V.omega) b H

theorem real_chart (hd : Dyadic V d) (hs : ∀ z, V.mem z S ↔ SignedCut V z) :
    ∃ b c E H, RealChart V d S b c E H := by
  obtain ⟨E,ch⟩ := make_signed_chart hd hs
  obtain ⟨H,inv⟩ := invert_chart ch
  obtain ⟨b,rb⟩ := signed_borel V (V.power V.omega)
  obtain ⟨c,rc⟩ := signed_borel V S
  exact ⟨b,c,E,H,ch,inv,rb,rc,signed_chart_meas ch rb rc,decoder_meas ch inv rb rc⟩

end
end IU11122
