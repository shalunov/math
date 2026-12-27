import OmissionPredicates1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Forcing
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary IU1795.Ordinary.Fourth IU1795.Ordinary.Weight
open IU1795.Ordinary.Normalize IU1795.Ordinary.Cauchy IU1795.Ordinary.Scalar
open IU1795.Ordinary.Banach IU1795.Ordinary.Density
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O : S.{u}}

variable {s : Scene M B} {a b c i j k z f X e m r o D Z K T : S.{u}}
  {d g : Weight.Raw.{u}}
set_option maxHeartbeats 1600000

theorem readEmbedding (h : g.Sound s.V) (hf : f ∈ s.V) :
    Here.embedding s g.X g.mul g.opens d.X d.mul d.opens f ↔ Images.TopEmbedding s.V g d f := by
  constructor
  · rintro ⟨inj,map,cont,inv⟩
    refine ⟨⟨hf,inj,?_⟩,?_,?_⟩
    · intro x y z u v w t a b c
      obtain ⟨i,j,k⟩ := s.triple h.product t
      exact map _ i _ j _ k _ (s.edge hf a).2 _ (s.edge hf b).2 _ (s.edge hf c).2 t a b c
    · intro _ hu
      obtain ⟨_,w,r⟩ := cont _ hu
      exact ⟨_,w,fun _ i _ a => r _ i _ (s.edge hf a).2 a⟩
    intro _ hw
    obtain ⟨_,u,r⟩ := inv _ hw
    exact ⟨_,u,fun _ i _ a => r _ i _ (s.edge hf a).2 a⟩
  intro a
  refine ⟨a.inj,fun _ _ _ _ _ _ _ _ _ _ _ _ => a.map,?_,?_⟩
  · intro _ hu
    obtain ⟨_,w,r⟩ := a.continuous _ hu
    exact ⟨_,w,fun _ i _ _ => r _ i _⟩
  intro _ hw
  obtain ⟨_,u,r⟩ := a.inverse _ hw
  exact ⟨_,u,fun _ i _ _ => r _ i _⟩

theorem readOmission (h : g.Sound s.V) :
    Here.omits s T g.X g.mul g.opens ↔ Omitted s.V s.N T g := by
  constructor
  · intro r _ ht d eq u a f v
    exact r _ ht _ u.carrier _ (s.down u.carrier u.unit) _ u.product _ u.inverse _ u.topology
      _ u.modeIn ⟨eq,groupOfSound u,(readOption u).mpr a⟩ f v.inside
      ((readEmbedding h v.inside).mpr v)
  intro r _ ht A hA y _ b hb q hq w hw z hz row _ hf v
  obtain ⟨eq,u,a⟩ := (readRow (d := ⟨A,y,b,q,w,z⟩) hA hb hq hw hz).mp row
  exact r _ ht _ eq u a _ ((readEmbedding (d := ⟨A,y,b,q,w,z⟩) h hf).mp v)

theorem readComplete : Here.complete s X D Z ↔ InternallyComplete s.V s.N X D Z := by
  constructor
  · intro h f hf fn u
    obtain ⟨a,ha,w⟩ := h f hf fn u
    refine ⟨_,ha,fun n k hn => ?_⟩
    obtain ⟨_,i,j⟩ := w n k hn
    exact ⟨_,i,fun _ a b _ t => j _ a b _ (s.edge hf t).2 t⟩
  intro h f hf fn u
  obtain ⟨_,ha,w⟩ := h f hf fn u
  refine ⟨_,ha,fun n k hn => ?_⟩
  obtain ⟨_,i,j⟩ := w n k hn
  exact ⟨_,i,fun _ a b _ _ => j _ a b _⟩

theorem readTranslation (h : g.Sound s.V) (hd : D ∈ s.V) (hz : Z ∈ s.V)
    (v : Here.compatible s g.X g.opens D Z) :
    Here.translation s g.e g.mul D ↔ Images.MetricGuest s.V s.N g D Z := by
  refine ⟨fun ⟨c,t⟩ => ⟨⟨h,?_⟩,(readMetric h hd hz).mp v,?_⟩,
    fun a => ⟨fun _ _ _ _ _ _ => a.comm,fun _ _ _ _ _ _ z _ _ => a.translate z _⟩⟩
  · intro x y z a
    obtain ⟨i,j,k⟩ := s.triple h.product a
    exact c _ i _ j _ k a
  intro x y z a _ b
  obtain ⟨i,j,k⟩ := s.triple h.product a
  exact t _ i _ j _ k a _ (s.edge hd b).2 b

theorem guestReading (w : Images.MetricGuest s.V s.N g D Z)
    (u : InternallyComplete s.V s.N g.X D Z)
    (l : SmallWeight s.V g.opens K) (p : SmallDensity s.V g.X g.opens K)
    (o : Omitted s.V s.N T g) : Here.guest s T K g.X g.e g.mul g.inv g.opens D Z := by
  have q := (readMetric w.sound w.metric.distance w.metric.values).mpr w.metric
  exact ⟨groupOfSound w.sound,q,
    (readTranslation w.sound w.metric.distance w.metric.values q).mpr w,
    readComplete.mpr u,l,p,(readOmission w.sound).mpr o⟩

end IU1795.Forcing
end
