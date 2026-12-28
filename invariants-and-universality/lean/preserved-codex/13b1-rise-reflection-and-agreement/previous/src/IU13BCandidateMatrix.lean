import IU13BCandidateLocal

namespace IU13B.ModelBT.Wadge.Projective.Candidate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1500000

theorem challenge_matrix (M : ZFCModel.{0}) (h t g u v A c f : M.obj) :
    ∃ S, ∀ x y a b, real M x → real M y → M.Map a M.omega M.omega → M.Map b M.omega M.omega →
      (matrix M S x y a b ↔ Challenge M M.omega M.empty h t g u v A c f x y a b) := by
  obtain ⟨P,p⟩ := M.cartesian (M.power M.omega) (M.power M.omega)
  obtain ⟨Y,l⟩ := M.map_space M.omega M.omega
  obtain ⟨Q,w⟩ := M.cartesian Y Y
  obtain ⟨S,d⟩ := M.relate P Q
    (push M.omega (push M.empty (push h (push t (push g (push u (push v (push A (push c (M.env f))))))))))
    (fun s => ∃ x y a b, s 0 = M.ordered x y ∧ s 1 = M.ordered a b ∧
      Challenge M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 11) x y a b)
    (by repeat first | apply dChallenge | apply ZFCModel.D.orderedEq |
      apply ZFCModel.D.both | apply ZFCModel.D.some)
  change M.Rel P Q S (fun i j => ∃ x y a b, i = M.ordered x y ∧ j = M.ordered a b ∧
      Challenge M M.omega M.empty h t g u v A c f x y a b) at d
  refine ⟨S,fun x y a b hx hy ma mb => ?_⟩
  unfold matrix
  rw [d.2 _ _ ((p _).mpr ⟨x,y,hx,hy,rfl⟩) ((w _).mpr ⟨a,b,(l _).mpr ma,(l _).mpr mb,rfl⟩)]
  constructor
  · rintro ⟨_,_,_,_,s,k,e⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) s
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) k
    exact e
  exact fun e => ⟨_,_,_,_,rfl,rfl,e⟩

theorem project (top : ∀ P, M.mem P T ↔ CantorOpen M P)
    (c : Generated M (M.power M.omega) T C) (p : Pairing M h)
    (ht : M.mem t M.omega) (hg : M.mem g M.omega) (hu : M.mem u M.omega) (hv : M.mem v M.omega)
    (hd : M.mem D C) :
    ∃ S, OpenMatrix M S ∧ ∀ x y, real M x → real M y →
      (Search M h t g u v D x y ↔ ∃ a, M.Map a M.omega M.omega ∧
        ∀ b, M.Map b M.omega M.omega → matrix M S x y a b) := by
  obtain ⟨A,k,f,d⟩ := reader top c hd
  obtain ⟨S,s⟩ := challenge_matrix M h t g u v A k f
  refine ⟨S,?_,?_⟩
  · intro x y a b hx hy ma mb m
    obtain ⟨n,hn,e⟩ := challenge_local p ht hg hu hv ma mb ((s _ _ _ _ hx hy ma mb).mp m)
    refine ⟨n,hn,?_⟩
    intro x' y' a' b' hx' hy' ma' mb' r q l o
    exact (s _ _ _ _ hx' hy' ma' mb').mpr (e _ _ _ _ ma' mb' r q l o)
  intro x y hx hy
  refine (search_iff p d t g u v x y).trans (exists_congr fun a => and_congr_right fun ma => ?_)
  exact forall_congr' fun b => imp_congr_right fun mb => (s _ _ _ _ hx hy ma mb).symm

/-- An interpreted member of the search can be used directly as a
countable transitive candidate when the Borel side enforces extensionality. -/
theorem search_collapse (s : Search M h t g u v D x y)
    (ext : ∀ r R, real M r → M.mem r D → M.Rel M.omega M.omega R (Bit M h t r) → Extensional M R) :
    ∃ r R f T, real M r ∧ M.mem r D ∧ M.Rel M.omega M.omega R (Bit M h t r) ∧
      CollapseOf M M.omega R f T ∧ M.InjOn f M.omega ∧
      (∀ n, M.mem n M.omega → Arguments M h g u v r x y n) ∧
      ∀ φ a, (∀ n, M.mem (a n) M.omega) →
        (Sat M M.omega (Bit M h t r) a φ ↔ Sat M T M.mem (M.app f ∘ a) φ) := by
  obtain ⟨r,R,hr,m,d,l,q⟩ := s
  obtain ⟨f,T,c,i⟩ := collapse l (ext r R hr m d)
  exact ⟨r,R,f,T,hr,m,d,c,i,q,truth_collapse d c i⟩

end IU13B.ModelBT.Wadge.Projective.Candidate
