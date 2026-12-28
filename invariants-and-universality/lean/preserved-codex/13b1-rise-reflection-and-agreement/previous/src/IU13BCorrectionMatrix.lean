import IU13BCorrectionTape

namespace IU13B.ModelBT.Wadge.Projective.Columns
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
variable {M : ZFCModel.{0}}
  {A D H K T B P R S W U V X Y F t c f e a b x y i j k m n p q u v z : M.obj}
set_option maxHeartbeats 900000

def Outside (M : ZFCModel.{0}) (D A R : M.obj) :=
  ∀ x y, real M x → real M y → ¬M.mem x D → (M.atPair A x y ↔
    ∃ a, M.Map a M.omega M.omega ∧ ∀ b, M.Map b M.omega M.omega → matrix M R x y a b)

theorem switch_spec (r : Index M A D T K e c f) (top : ∀ U, M.mem U T ↔ CantorOpen M U)
    (out : Outside M D A R) (hx : real M x) (hy : real M y) :
    M.atPair A x y ↔ ∃ p, M.Map p M.omega M.omega ∧
      ∀ b, M.Map b M.omega M.omega → Switch M M.omega M.empty A R c f e x y p b := by
  have z := M.laws.infinity.1.1
  constructor
  · intro h
    by_cases m : M.mem x D
    · obtain ⟨i,hi,rfl⟩ := r.allRows _ m
      obtain ⟨a,ma,l⟩ := tested r hy h
      obtain ⟨p,mp,q,t⟩ := cons ma (M.laws.infinity.1.2 _ hi)
      exact ⟨p,mp,fun b mb => (switch_iff mp mb t).mpr
        (.inr ⟨i,_,hi,q,(r.rows.2 _ hi).2,.self _ _ _,l _ (mb.2 _ z).1⟩)⟩
    obtain ⟨a,ma,l⟩ := (out _ _ hx hy m).mp h
    obtain ⟨p,mp,q,t⟩ := cons ma z
    refine ⟨p,mp,fun b mb => (switch_iff mp mb t).mpr (.inl ⟨q,?_,l b mb⟩)⟩
    obtain ⟨h',s⟩ := r.rows.2 _ (mb.2 _ z).1
    exact ⟨_,s,fun v => m (v.symm ▸ h')⟩
  rintro ⟨p,mp,u⟩
  obtain ⟨a,t⟩ := tail mp
  have ch (b) (mb : M.Map b M.omega M.omega) := (switch_iff mp mb t).mp (u b mb)
  rcases M.pred _ (mp.2 _ z).1 with eq|⟨i,hi,eq⟩
  · have test (b) (mb : M.Map b M.omega M.omega) :=
      (ch b mb).resolve_right (fun ⟨j,_,_,s,_⟩ => M.succ_ne j (s.symm.trans eq))
    have no : ¬M.mem x D := by
      intro m
      obtain ⟨i,hi,rfl⟩ := r.allRows _ m
      obtain ⟨b,mb,e₀⟩ := const_challenge hi
      obtain ⟨w,w',ne⟩ := (test b mb).2.1
      rw [e₀] at w'
      exact ne (map_at r.rows w')
    exact (out _ _ hx hy no).mpr ⟨a,t.1,fun _ h => (test _ h).2.2⟩
  have read (n) (hn : M.mem n M.omega) : same M n (M.app e i) x ∧
      Test M A c f (M.app e i) y a n := by
    obtain ⟨b,mb,hb⟩ := const_challenge hn
    obtain ⟨j,w,hj,q,s,l⟩ := (ch b mb).resolve_left (fun h => M.succ_ne i (eq.symm.trans h.1))
    obtain rfl := M.succ_inj hi hj (eq.symm.trans q)
    rw [hb,←map_at r.rows s] at l
    exact l
  have aeq := same_all (r.reals _ (r.rows.2 _ hi).1) hx (fun _ hn => (read _ hn).1)
  rw [←aeq]
  exact certified r top hi hy t.1 (fun _ hn => (read _ hn).2)

def Realizes (M : ZFCModel.{0}) (A R c f e S : M.obj) :=
  ∀ x y p b, real M x → real M y → M.Map p M.omega M.omega → M.Map b M.omega M.omega →
    (matrix M S x y p b ↔ Switch M M.omega M.empty A R c f e x y p b)

theorem switch_set (A R c f e : M.obj) : ∃ S, Realizes M A R c f e S := by
  obtain ⟨P,t⟩ := M.cartesian (M.power M.omega) (M.power M.omega)
  obtain ⟨Y,l⟩ := M.map_space M.omega M.omega
  obtain ⟨Q,w⟩ := M.cartesian Y Y
  obtain ⟨S,h⟩ := M.relate P Q
    (push M.omega (push M.empty (push A (push R (push c (push f (M.env e)))))))
    (fun s => ∃ x y p b, s 0 = M.ordered x y ∧ s 1 = M.ordered p b ∧
      Switch M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) x y p b)
    (by repeat first | apply dSwitch | apply D.orderedEq | apply D.both | apply D.some)
  change M.Rel P Q S (fun u v => ∃ x y p b, u = M.ordered x y ∧ v = M.ordered p b ∧
    Switch M M.omega M.empty A R c f e x y p b) at h
  refine ⟨S,fun x y p b hx hy mp mb => ?_⟩
  unfold matrix
  rw [h.2 _ _ ((t _).mpr ⟨x,y,hx,hy,rfl⟩) ((w _).mpr ⟨p,b,(l _).mpr mp,(l _).mpr mb,rfl⟩)]
  constructor
  · rintro ⟨_,_,_,_,s,v,u⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) s
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) v
    exact u
  exact fun v => ⟨_,_,_,_,rfl,rfl,v⟩

end IU13B.ModelBT.Wadge.Projective.Columns
