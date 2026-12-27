import IU13BGmEmission

/-! The payoff and decisions of both players are interpreted in one
membership model. The source set W and target set A are model objects. -/
namespace IU13B.ModelBT.Wadge
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}
variable {S H U V i n m x e u v x' e' u' v' : M.obj}
variable {W A P t a b a' b' f : M.obj}

theorem same.self (M : ZFCModel.{u}) (i x : M.obj) : same M i x x := fun _ _ => Iff.rfl

theorem emission_local (p : schedule M M.omega e f)
    (r : reads M M.omega f u a) (s : reads M M.omega f v b)
    (he : real M e) (he' : real M e') (w : output M M.omega e' u' v' a' b')
    (hn : M.mem n M.omega) (h : same M (M.app f n) e e')
    (l : same M (M.app f n) u u') (k : same M (M.app f n) v v') :
    same M n a a' ∧ same M n b b' := by
  obtain ⟨g,q,r',s'⟩ := w
  have both (i) (hi : M.mem i n) : (M.mem i a ↔ M.mem i a') ∧ (M.mem i b ↔ M.mem i b') := by
    have d := M.omega_ord.1 _ hn _ hi
    have t := (p.1.2 i d).2
    have z := (q.1.2 i d).2
    rw [← schedule.agree he he' p q hn h i hi] at z
    have lim := (p.2.2 _ _ _ _ t (p.1.2 _ hn).2).mp hi
    exact ⟨(r.2 _ _ t).trans ((l _ lim).trans (r'.2 _ _ z).symm),
      (s.2 _ _ t).trans ((k _ lim).trans (s'.2 _ _ z).symm)⟩
  exact ⟨fun _ t => (both _ t).1,fun _ t => (both _ t).2⟩

theorem output_unique (he : real M e) (d : output M M.omega e u v a b)
    (d' : output M M.omega e u v a' b') : a = a' ∧ b = b' := by
  obtain ⟨f,p,r,s⟩ := d
  have h (i) (hi : M.mem i M.omega) := emission_local p r s he he d'
    (M.laws.infinity.1.2 i hi) (.self _ _ _) (.self _ _ _) (.self _ _ _)
  obtain ⟨_,_,z,w⟩ := d'
  have l (i) := (M.mem_succ i i).mpr (.inr rfl)
  exact ⟨real_ext ((M.laws.power_spec _ _).mpr r.1) ((M.laws.power_spec _ _).mpr z.1)
      (fun i hi => (h _ hi).1 i (l i)),
    real_ext ((M.laws.power_spec _ _).mpr s.1) ((M.laws.power_spec _ _).mpr w.1)
      (fun i hi => (h _ hi).2 i (l i))⟩

def winII (M : ZFCModel.{u}) (w W A x e u v : M.obj) :=
  ∃ a b, output M w e u v a b ∧ (M.mem x W ↔ M.atPair A a b)

theorem winII_def (M : ZFCModel.{u}) (w W A x e u v : Nat) :
    M.D (fun s => winII M (s w) (s W) (s A) (s x) (s e) (s u) (s v)) := by
  unfold winII
  repeat first | apply output_def | apply D.iff | apply D.atom | apply D.atPair |
    apply D.both | apply D.some

/-- The set of winning transcripts is obtained by first-order Separation
on the product of two real squares. No membership test is external. -/
theorem payoff (h : M.Product (M.power M.omega) (M.power M.omega) P) (W A : M.obj) :
    ∃ R, M.Rel P P R (fun j k => ∃ x e u v, j = M.ordered x e ∧ k = M.ordered u v ∧
      M.sub u e ∧ M.sub v e ∧ winII M M.omega W A x e u v) ∧
      ∀ x e u v, real M x → real M e → real M u → real M v → M.sub u e → M.sub v e →
        (M.atPair R (M.ordered x e) (M.ordered u v) ↔ winII M M.omega W A x e u v) := by
  obtain ⟨R,r⟩ := M.relate P P (push M.omega (push W (M.env A)))
    (fun s => ∃ x e u v, s 0 = M.ordered x e ∧ s 1 = M.ordered u v ∧ M.sub u e ∧
      M.sub v e ∧ winII M (s 2) (s 3) (s 4) x e u v)
    (by repeat first | apply winII_def | apply D.both | apply D.some |
      apply D.orderedEq | apply D.sub)
  refine ⟨R,r,?_⟩
  intro x e u v hx he hu hv su sv
  rw [r.2 _ _ ((h _).mpr ⟨x,e,hx,he,rfl⟩) ((h _).mpr ⟨u,v,hu,hv,rfl⟩)]
  constructor
  · rintro ⟨_,_,_,_,p,q,_,_,w⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) p
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) q
    exact w
  · exact fun w => ⟨x,e,u,v,rfl,rfl,su,sv,w⟩

/-- History tokens include the round number. I sees the completed earlier
rounds. II additionally sees I's current bit. -/
def token (M : ZFCModel.{u}) (w S : M.obj) (later : Prop) :=
  ∀ t, M.mem t S → ∃ i n a b c d p q r,
    M.mem i w ∧ ((later ∧ n = M.succ i) ∨ (¬later ∧ n = i)) ∧
    M.sub a n ∧ M.sub b i ∧ M.sub c b ∧ M.sub d b ∧
    p = M.ordered a b ∧ q = M.ordered c d ∧ r = M.ordered p q ∧ t = M.ordered i r

def winsI (M : ZFCModel.{u}) (W A S : M.obj) :=
  token M M.omega S False ∧
  ∀ x e u v, real M x → real M e → real M u → real M v → M.sub u e → M.sub v e →
    againstI M S x e u v → ¬winII M M.omega W A x e u v

def winsII (M : ZFCModel.{u}) (W A H U V : M.obj) :=
  token M M.omega H True ∧ M.sub U H ∧ M.sub V H ∧
  ∀ x e u v, real M x → real M e → real M u → real M v →
    againstII M H U V x e u v → winII M M.omega W A x e u v

def determined (M : ZFCModel.{u}) (W A : M.obj) :=
  (∃ S, winsI M W A S) ∨ ∃ H U V, winsII M W A H U V

theorem valid_reply (h : winsII M W A H U V) (he : real M u) (hv : real M v)
    (p : againstII M H U V x e u v) : M.sub u e ∧ M.sub v e := by
  constructor
  · intro i hi
    obtain ⟨_,rfl,t,z,_⟩ := p i ((M.laws.power_spec _ _).mp he _ hi)
    obtain ⟨a,b,c,d,j,k,l,aa,bb,cc,dd,r,s,q,w⟩ := z.mp hi
    exact t.mpr ⟨a,b,c,d,j,k,l,aa,bb,cc,dd,r,s,q,h.2.1 _ w⟩
  · intro i hi
    obtain ⟨_,rfl,t,_,z⟩ := p i ((M.laws.power_spec _ _).mp hv _ hi)
    obtain ⟨a,b,c,d,j,k,l,aa,bb,cc,dd,r,s,q,w⟩ := z.mp hi
    exact t.mpr ⟨a,b,c,d,j,k,l,aa,bb,cc,dd,r,s,q,h.2.2.1 _ w⟩

end IU13B.ModelBT.Wadge
