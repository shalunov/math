import IU13BCandidateEncode

namespace IU13B.ModelBT.Wadge.Projective.Candidate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1500000

theorem encoder_collapse (d : M.Rel M.omega M.omega R (Bit M h t r))
    (k : Writes M h t s g u v r f x y)
    (tr : M.isTrans T) (m : M.Map f M.omega T) (o : M.Onto f M.omega T) :
    CollapseOf M M.omega R f T := by
  refine ⟨m,?_,tr,?_⟩
  · intro a ha
    obtain ⟨i,hi,w⟩ := o a ha
    exact ⟨i,hi,w ▸ (m.2 _ hi).2⟩
  intro i j a b hi hj z e
  rw [←map_at m z,←map_at m e]
  exact (d.2 _ _ hi hj).trans (k.rel _ _ hi hj)

theorem encoder_naturals (k : Writes M h t s g u v r f x y)
    (sub : M.sub M.omega T) (o : M.Onto f M.omega T) : Naturals M M.omega h t s r := by
  constructor
  · intro n hn
    obtain ⟨i,hi,l⟩ := o n (sub _ hn)
    exact ⟨i,hi,(k.nat _ _ hn hi).mpr l⟩
  intro n hn i hi b j hj
  rw [k.rel _ _ hj hi,(k.nat _ _ hn hi).mp b]
  constructor
  · intro e
    exact ⟨_,M.omega_ord.1 _ hn _ e,e,(k.nat _ _ (M.omega_ord.1 _ hn _ e) hj).mpr rfl⟩
  rintro ⟨l,hl,v,z⟩
  rwa [(k.nat _ _ hl hj).mp z]

theorem encoder_represents {b : M.obj → Prop} (k : Writes M h t s g u v r f x y)
    (hi : M.mem i M.omega) (ha : real M a) (e : M.app f i = a)
    (m : ∀ n, M.mem n M.omega → (M.mem n a ↔ b n)) : Represents M M.omega h t s r i b := by
  intro j hj
  rw [k.rel _ _ hj hi,e]
  constructor
  · intro c
    have hn := (M.laws.power_spec _ _).mp ha _ c
    exact ⟨_,hn,(k.nat _ _ hn hj).mpr rfl,(m _ hn).mp c⟩
  rintro ⟨n,hn,d,c⟩
  rw [(k.nat _ _ hn hj).mp d]
  exact (m _ hn).mpr c

theorem complete {φ : Formula} (p : Pairing M h) (z : Tags M t s g u v)
    (hx : real M x) (hy : real M y) (hw : real M w) (c : CandidateTruth M φ w x y) :
    ∃ r R, real M r ∧ Diagram M φ M.omega h t s g u v r w ∧
      M.Rel M.omega M.omega R (Bit M h t r) ∧ Founded M R ∧
      ∀ n, M.mem n M.omega → Arguments M h g u v r x y n := by
  obtain ⟨T,tr,⟨f,m,inj,o⟩,sub,bx,by',bw,a⟩ := c
  obtain ⟨r,hr,l⟩ := writes p z m x y
  obtain ⟨R,d⟩ := decode M h t r
  have e := encoder_collapse d l tr m o
  obtain ⟨i,hi,ix⟩ := o _ bx
  obtain ⟨j,hj,jy⟩ := o _ by'
  obtain ⟨k,hk,kw⟩ := o _ bw
  refine ⟨r,R,hr,⟨(ext_iff d).mpr (extensional_of_collapse e inj),encoder_naturals l sub o,
    i,hi,j,hj,k,hk,encoder_represents l hi hx ix (fun _ hn => (l.args _ hn).1),
    encoder_represents l hj hy jy (fun _ hn => (l.args _ hn).2),
    encoder_represents l hk hw kw (fun _ _ => Iff.rfl),?_⟩,d,founded_of_collapse e,l.args⟩
  have eq : M.app f ∘ push i (push j (M.env k)) = push x (push y (M.env w)) := by
    funext i'
    rcases i' with _|_|n
    · exact ix
    · exact jy
    exact kw
  apply (truth_collapse d e inj φ _ (by rintro (_|_|n); exact hi; exact hj; exact hk)).mpr
  rwa [eq]

theorem projective (top : ∀ P, M.mem P T ↔ CantorOpen M P)
    (c : Generated M (M.power M.omega) T C) (φ : Formula) (hw : real M w) :
    ∃ S, OpenMatrix M S ∧ ∀ x y, real M x → real M y →
      (CandidateTruth M φ w x y ↔ ∃ a, M.Map a M.omega M.omega ∧
        ∀ b, M.Map b M.omega M.omega → matrix M S x y a b) := by
  obtain ⟨h,p⟩ := pairing_exists M
  have z := tags M
  obtain ⟨D,hd,b⟩ := diagram_event top c p z.rel z.nat z.arg z.fst z.snd φ w
  obtain ⟨S,o,e⟩ := project top c p z.rel z.arg z.fst z.snd hd
  refine ⟨S,o,fun x y hx hy => Iff.trans ?_ (e _ _ hx hy)⟩
  constructor
  · intro v
    obtain ⟨r,R,hr,diag,d,l,u⟩ := complete p z hx hy hw v
    exact ⟨r,R,hr,(b _ hr).mpr diag,d,l,u⟩
  rintro ⟨r,R,hr,m,d,l,u⟩
  exact sound hx hy hw d l ((b _ hr).mp m) u

end IU13B.ModelBT.Wadge.Projective.Candidate
