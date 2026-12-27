import UseBoundCode

/-! A bounded computation must never issue a false answer. Once issued
its answer persists along every longer name of the oracle. Conversely a
defined value is issued by all sufficiently long names. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000

variable {o q y i n v f r g a : V}

def BRun (q y : V) (p : Prop) (test : V → V → Prop) :=
  (∀ n s, h.BCode q y n s → test n s →
    p ∧ ∀ m t, h.BCode q y m t → M.Sub n m → test m t) ∧
  (p → ∃ k, M.E k M.N ∧ ∀ n s, h.BCode q y n s → M.Sub k n → test n s)

def BTrack (q y f r : V) :=
  ∀ i v, M.E i M.N → M.E v M.N → h.BRun q y (M.App f i v) (fun _ s => h.BHit r s i v)

theorem bseed : h.BTrack q y y q := by
  intro i v hi hv
  constructor
  · intro n s c hit
    obtain ⟨e,p⟩ := (c.2.2 i v hi hv).mp hit
    exact ⟨p,fun _ _ d nm => (d.2.2 _ _ hi hv).mpr ⟨nm _ e,p⟩⟩
  · exact fun p => ⟨_,h.ind.2 _ hi,fun _ _ c kn =>
      (c.2.2 _ _ hi hv).mpr ⟨kn _ h.ord_next,p⟩⟩

variable {p p' : Prop} {T T' : V → V → Prop}

theorem bconst (a : ∀ n s, h.BCode q y n s → (T n s ↔ p)) : h.BRun q y p T := by
  exact ⟨fun n s c r =>
      ⟨(a n s c).mp r,fun _ _ d _ => (a _ _ d).mpr ((a _ _ c).mp r)⟩,
    fun e => ⟨_,h.ind.1,fun _ _ c _ => (a _ _ c).mpr e⟩⟩

theorem band (l : h.BRun q y p T) (r : h.BRun q y p' T') :
    h.BRun q y (p ∧ p') (fun n s => T n s ∧ T' n s) := by
  constructor
  · rintro n s c ⟨a,b⟩
    obtain ⟨u,f⟩ := l.1 n s c a
    obtain ⟨v,g⟩ := r.1 n s c b
    exact ⟨⟨u,v⟩,fun m t d e => ⟨f m t d e,g m t d e⟩⟩
  · rintro ⟨u,v⟩
    obtain ⟨j,hj,f⟩ := l.2 u
    obtain ⟨k,hk,g⟩ := r.2 v
    obtain ⟨b,hb,jb,kb⟩ := h.take_max hj hk
    exact ⟨b,hb,fun n s c e =>
      ⟨f _ _ c (fun _ x => e _ (jb _ x)),g _ _ c (fun _ x => e _ (kb _ x))⟩⟩

theorem bmap (w : h.BRun q y p T) (u : p ↔ p')
    (v : ∀ n s, h.BCode q y n s → (T n s ↔ T' n s)) : h.BRun q y p' T' := by
  constructor
  · intro n s c e
    obtain ⟨a,f⟩ := w.1 _ _ c ((v _ _ c).mpr e)
    exact ⟨u.mp a,fun _ _ d l => (v _ _ d).mp (f _ _ d l)⟩
  · intro b
    obtain ⟨k,hk,w⟩ := w.2 (u.mpr b)
    exact ⟨k,hk,fun _ _ d l => (v _ _ d).mp (w _ _ d l)⟩

theorem bex {X : Type u} (A : X → Prop) (B : X → V → V → Prop)
    (each : ∀ i, h.BRun q y (A i) (B i)) :
    h.BRun q y (∃ i, A i) (fun n s => ∃ i, B i n s) := by
  constructor
  · rintro n s c ⟨i,e⟩
    obtain ⟨a,f⟩ := (each i).1 _ _ c e
    exact ⟨⟨i,a⟩,fun _ _ d l => ⟨i,f _ _ d l⟩⟩
  · rintro ⟨i,a⟩
    obtain ⟨k,hk,w⟩ := (each i).2 a
    exact ⟨k,hk,fun _ _ d l => ⟨i,w _ _ d l⟩⟩

namespace BR
noncomputable section
variable {h : M.Model}

def bpair (g a : h.BR o) : h.BR o :=
  let P := pred h o
  g.test (Z h o) (a.test (Z h o) ((S h o).comp ((P.comp g).pair (P.comp a))))

def bcomp (g a : h.BR o) : h.BR o :=
  a.test (Z h o) (g.comp ((L h o).pair ((pred h o).comp a)))

theorem bpair_spec (g a : h.BR o) (s i v : BN M) :
    h.BHit (g.bpair a).g s.val i.val v.val ↔
      ∃ j k : BN M, h.BHit g.g s.val i.val j.val ∧ h.BHit a.g s.val i.val k.val ∧
        M.Enc h.pairTable j.val k.val v.val := by
  rw [h.bhit_bn]
  constructor
  · intro e
    rcases h.bcases (g (h.bp s i)) with u|⟨j,u⟩
    · simp [bpair,test,u] at e
    rcases h.bcases (a (h.bp s i)) with b|⟨k,b⟩
    · simp [bpair,test,u,b] at e
    simp [bpair,test,u,b] at e
    exact ⟨j,k,(h.bhit_bn _ _ _ _).mpr u,(h.bhit_bn _ _ _ _).mpr b,e ▸ h.benc _ _⟩
  · rintro ⟨j,k,u,b,e⟩
    have ve : h.bp j k = v := Subtype.ext (h.enc_val (h.benc _ _) e)
    simp [bpair,test,(h.bhit_bn _ _ _ _).mp u,(h.bhit_bn _ _ _ _).mp b,ve]

theorem bcomp_spec (g a : h.BR o) (s i v : BN M) :
    h.BHit (g.bcomp a).g s.val i.val v.val ↔
      ∃ j : BN M, h.BHit a.g s.val i.val j.val ∧ h.BHit g.g s.val j.val v.val := by
  rw [h.bhit_bn]
  constructor
  · intro e
    rcases h.bcases (a (h.bp s i)) with u|⟨j,u⟩
    · simp [bcomp,test,u] at e
    simp [bcomp,test,u] at e
    exact ⟨j,(h.bhit_bn _ _ _ _).mpr u,(h.bhit_bn _ _ _ _).mpr e⟩
  · rintro ⟨j,u,b⟩
    simp [bcomp,test,(h.bhit_bn _ _ _ _).mp u,(h.bhit_bn _ _ _ _).mp b]

end
end BR

theorem bpair_rule {G A : h.BR o} (pg : M.Partial g) (pa : M.Partial a)
    (tg : h.BTrack q y g G.g) (ta : h.BTrack q y a A.g)
    (ef : ∀ i v, M.App f i v ↔ ∃ j k, M.App g i j ∧ M.App a i k ∧ M.Enc h.pairTable j k v) :
    h.BTrack q y f (G.bpair A).g := by
  intro i v hi hv
  apply h.bmap (h.bex (fun j : BN M => ∃ k : BN M,
      M.App g i j.val ∧ M.App a i k.val ∧ M.Enc h.pairTable j.val k.val v)
    (fun j _ s => ∃ k : BN M,
      h.BHit G.g s i j.val ∧ h.BHit A.g s i k.val ∧ M.Enc h.pairTable j.val k.val v)
    (fun j => h.bex _ _ (fun k => h.band (tg _ _ hi j.property)
      (h.band (ta _ _ hi k.property) (h.bconst (fun _ _ _ => Iff.rfl))))))
  · rw [ef]
    exact ⟨fun ⟨j,k,z⟩ => ⟨j.val,k.val,z⟩,fun ⟨j,k,b,c,e⟩ =>
      ⟨⟨j,(h.use_mem pg b).2⟩,⟨k,(h.use_mem pa c).2⟩,b,c,e⟩⟩
  · exact fun _ _ c => (G.bpair_spec A ⟨_,h.bcode_nat c⟩ ⟨i,hi⟩ ⟨v,hv⟩).symm

theorem bcomp_rule {G A : h.BR o} (pa : M.Partial a)
    (tg : h.BTrack q y g G.g) (ta : h.BTrack q y a A.g)
    (ef : ∀ i v, M.App f i v ↔ ∃ j, M.App a i j ∧ M.App g j v) :
    h.BTrack q y f (G.bcomp A).g := by
  intro i v hi hv
  apply h.bmap (h.bex (fun j : BN M => M.App a i j.val ∧ M.App g j.val v)
    (fun j _ s => h.BHit A.g s i j.val ∧ h.BHit G.g s j.val v)
    (fun j => h.band (ta _ _ hi j.property) (tg _ _ j.property hv)))
  · rw [ef]
    exact ⟨fun ⟨j,z⟩ => ⟨j.val,z⟩,fun ⟨j,b,c⟩ => ⟨⟨j,(h.use_mem pa b).2⟩,b,c⟩⟩
  · exact fun _ _ c => (G.bcomp_spec A ⟨_,h.bcode_nat c⟩ ⟨i,hi⟩ ⟨v,hv⟩).symm

end IU872.ZF.Ops.Model
