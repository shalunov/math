import IU13BEmitOutput

/-! The graph itself is a set of M, built by Separation on the
product of five Cantor coordinates and one Baire coordinate. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {e u v a b f e' u' v' a' b' f' G : M.obj}

def record (M : ZFCModel.{u}) (e u v a b f : M.obj) :=
  M.ordered (M.ordered e (M.ordered (M.ordered u v) (M.ordered a b))) f

theorem record_inj (h : record M e u v a b f = record M e' u' v' a' b' f') :
    e = e' ∧ u = u' ∧ v = v' ∧ a = a' ∧ b = b' ∧ f = f' := by
  obtain ⟨k,j⟩ := ordered_inj (M := M) h
  obtain ⟨l,r⟩ := ordered_inj (M := M) k
  obtain ⟨s,t⟩ := ordered_inj (M := M) r
  exact ⟨l,(ordered_inj (M := M) s).1,(ordered_inj (M := M) s).2,
    (ordered_inj (M := M) t).1,(ordered_inj (M := M) t).2,j⟩

theorem record_def (M : ZFCModel.{u}) (z e u v a b f : Nat) :
    M.D (fun s => s z = record M (s e) (s u) (s v) (s a) (s b) (s f)) := by
  have h : M.D (fun s => ∃ p q t w, p = M.ordered (s u) (s v) ∧
      q = M.ordered (s a) (s b) ∧ t = M.ordered p q ∧
      w = M.ordered (s e) t ∧ s z = M.ordered w (s f)) := by int16410
  exact h.congr fun _ => ⟨fun ⟨_,_,_,_,rfl,rfl,rfl,rfl,k⟩ => k,
    fun k => ⟨_,_,_,_,rfl,rfl,rfl,rfl,k⟩⟩

def Graph (M : ZFCModel.{u}) (G : M.obj) :=
  ∀ z, M.mem z G ↔ ∃ e u v a b f, z = record M e u v a b f ∧
    real M e ∧ real M u ∧ real M v ∧ real M a ∧ real M b ∧ M.Map f M.omega M.omega ∧
    ∀ n, M.mem n M.omega → Stage M e u v a b f n

theorem graph_exists (M : ZFCModel.{u}) : ∃ G, Graph M G := by
  let C := M.power M.omega
  obtain ⟨P,p⟩ := M.cartesian C C
  obtain ⟨Q,q⟩ := M.cartesian P P
  obtain ⟨R,r⟩ := M.cartesian C Q
  obtain ⟨B,w⟩ := M.map_space M.omega M.omega
  obtain ⟨D,d⟩ := M.cartesian R B
  obtain ⟨G,t⟩ := M.cut D (M.env M.omega) (fun s => ∃ e u v a b f,
      s 0 = record M e u v a b f ∧
      ∀ n, M.mem n (s 1) → Stage M e u v a b f n)
    (by repeat first | apply stage_def | apply ZFCModel.D.some | apply ZFCModel.D.both | apply record_def |
        apply ZFCModel.D.every | apply ZFCModel.D.imp | apply ZFCModel.D.atom)
  change ∀ z, M.mem z G ↔ M.mem z D ∧ ∃ e u v a b f,
    z = record M e u v a b f ∧ ∀ n, M.mem n M.omega → Stage M e u v a b f n at t
  refine ⟨G,fun z => (t z).trans ?_⟩
  constructor
  · rintro ⟨m,e,u,v,a,b,f,k,test⟩
    obtain ⟨x,g,hx,hg,rfl⟩ := (d _).mp m
    obtain ⟨e',y,he,hy,rfl⟩ := (r _).mp hx
    obtain ⟨s,l,hs,hl,rfl⟩ := (q _).mp hy
    obtain ⟨u',v',hu,hv,rfl⟩ := (p _).mp hs
    obtain ⟨a',b',ha,hb,rfl⟩ := (p _).mp hl
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := record_inj (M := M) k
    exact ⟨_,_,_,_,_,_,rfl,he,hu,hv,ha,hb,(w _).mp hg,test⟩
  · rintro ⟨e,u,v,a,b,f,rfl,he,hu,hv,ha,hb,m,test⟩
    have h₁ := (p _).mpr ⟨u,v,hu,hv,rfl⟩
    have h₂ := (p _).mpr ⟨a,b,ha,hb,rfl⟩
    have h₃ := (q _).mpr ⟨_,_,h₁,h₂,rfl⟩
    have h₄ := (r _).mpr ⟨_,_,he,h₃,rfl⟩
    exact ⟨(d _).mpr ⟨_,_,h₄,(w _).mpr m,rfl⟩,e,u,v,a,b,f,rfl,test⟩

theorem Graph.read (h : Graph M G) (he : real M e) (hu : real M u) (hv : real M v)
    (ha : real M a) (hb : real M b) (m : M.Map f M.omega M.omega) :
    M.mem (record M e u v a b f) G ↔
      schedule M M.omega e f ∧ reads M M.omega f u a ∧ reads M M.omega f v b := by
  rw [h,schedule_reads_iff he hu hv ha hb m]
  constructor
  · rintro ⟨_,_,_,_,_,_,k,_,_,_,_,_,_,test⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := record_inj k
    exact test
  · exact fun t => ⟨_,_,_,_,_,_,rfl,he,hu,hv,ha,hb,m,t⟩

end IU13B.ModelBT.Wadge.Projective
