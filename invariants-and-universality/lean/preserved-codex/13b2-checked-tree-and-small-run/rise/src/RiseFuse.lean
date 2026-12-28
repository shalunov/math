import RiseStabilize
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open Cross
variable {I J₀ α₀ β₀ : V.obj}

theorem thread_desc (it : Iteration V P L T D₀) (c : Chain V P L f g)
    (h : Threaded V f g q) (m : V.mem i V.omega) : V.atPair L q (V.app g i) := by
  refine (it.order _ _ (thread_valid it c h) (c.rows.2 _ m).1).mpr ?_
  intro x w e
  obtain ⟨j,b,l⟩ := c.covers i x m ⟨w,e⟩
  rcases compare_indices m b with u|u
  · have d := (it.order _ _ (c.rows.2 j b).1 (c.rows.2 i m).1).mp (c.desc i j m b u)
    obtain ⟨v,t,s⟩ := d x w e
    refine ⟨v,(stable c h b l).mpr t,?_⟩
    rcases s with s|⟨r,pr,k⟩
    · exact .inl s
    have z := ord_mem V.laws.omegaTwo_spec.1.1 (c.times.2 j b).1
    exact .inr ⟨r,(stable_below c h b (z.1 _ l)).mpr pr,k⟩
  exact ⟨w,(stable c h m (c.nested j i b m u _ l)).mpr e,.inl rfl⟩

theorem thread_least (it : Iteration V P L T D₀) (c : Chain V P L f g)
    (h : Threaded V f g q) (b : V.mem r P) :
    V.atPair L r q ↔ ∀ i, V.mem i V.omega → V.atPair L r (V.app g i) := by
  have p := thread_valid it c h
  refine ⟨fun t _ m => it.transitive _ _ _ b p (c.rows.2 _ m).1 t (thread_desc it c h m),?_⟩
  intro z
  apply (it.order _ _ b p).mpr
  intro x v k
  obtain ⟨i,m,_,t⟩ := (thread_at h).mp k
  exact (it.order _ _ b (c.rows.2 i m).1).mp (z i m) _ _ t

theorem fusion (it : Iteration V P L T D₀) (c : Chain V P L f g) :
    ∃ q, V.mem q P ∧ Threaded V f g q ∧ (∀ i, V.mem i V.omega →
      ∀ r, Bank13B2.Prefix V q (V.app f i) r ↔ Bank13B2.Prefix V (V.app g i) (V.app f i) r) ∧
      ∀ r, V.mem r P → (V.atPair L r q ↔ ∀ i, V.mem i V.omega → V.atPair L r (V.app g i)) := by
  obtain ⟨q,h⟩ := threads c
  exact ⟨_,thread_valid it c h,h,fun _ m _ => stable_below c h m (refl _),
    fun _ b => thread_least it c h b⟩

/-- A dense choice of prefixes, each carrying a particular old member by its unchanged tail. -/
def Promise (V : ZFCModel.{0}) (P L A D a p : V.obj) :=
  ∀ x y, Bank13B2.Prefix V p a x → V.mem y P → early V y a → V.atPair L y x →
    ∃ z w d, V.mem z P ∧ early V z a ∧ V.atPair L z y ∧ V.mem w P ∧
      (∀ i t, V.atPair w i t → V.atPair z i t ∨ V.atPair p i t) ∧
      V.mem d A ∧ V.mem d D ∧ V.atPair L w d

theorem promised (it : Iteration V P L T D₀) (u : V.mem a V.omegaTwo)
    (m : V.mem p P) (e : V.mem r P) (b : V.atPair L r p) (l : V.sub B P)
    (t : Promise V P L A B a p) :
    ∃ d, V.mem d A ∧ V.mem d B ∧ Bank13B2.common V P L r d := by
  obtain ⟨x,h⟩ := prefix_exists V p a
  obtain ⟨y,k⟩ := prefix_exists V r a
  have o := ord_mem V.laws.omegaTwo_spec.1.1 u
  have v := prefix_condition it e o k
  have i := (it.order _ _ v (prefix_condition it m o h)).mpr
    (both_prefixes o k h ((it.order _ _ e m).mp b))
  obtain ⟨z,w,d,bz,ez,zy,bw,s,j,f,wd⟩ := t x y h v (prefix_early k) i
  obtain ⟨q,bq,qr,qz⟩ := (it.projections.restrict a u _ _ e k).2.2.2 _ bz ez zy
  have qp := it.transitive _ _ _ bq e m qr b
  have qw : V.atPair L q w := by
    apply (it.order _ _ bq bw).mpr
    intro x v n
    rcases s x v n with g|g
    · exact (it.order _ _ bq bz).mp qz _ _ g
    exact (it.order _ _ bq m).mp qp _ _ g
  exact ⟨_,j,f,q,bq,qr,it.transitive _ _ _ bq bw (l _ f) qw wd⟩

end IU13B2.Dyadic.InternalTree.Rise
