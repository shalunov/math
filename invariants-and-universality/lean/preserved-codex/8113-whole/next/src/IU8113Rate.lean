import IU8113Lookup

open IU16410 IU823FO IU821FO IU8111 Classical
noncomputable section
namespace IU8113
universe u
variable {M : Model.{u}} {F I : M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000


variable {f d m : Fn M} {W U b : Real M} {G : M.obj}

theorem normalize {f : Fn M} (c : Inside f)
    (l : ∀ n w, Mask (f n) w → Level n w)
    (e : ∀ i n, i ≤ n → ∀ x, Banned (f i) x → Banned (f n) x)
    (u : ∀ x, OpenAt U 0 x ↔ ∃ n, Banned (f n) x) :
    ∃ W, (∀ n, ExactMask (f n) n (stage W 0 n)) ∧ (∀ x, OpenAt W 0 x ↔ OpenAt U 0 x) := by
  let n := (Num.norm (V.root M)).hi
  obtain ⟨W,d⟩ := mark_set (fun _ w => Mask (f (lo w)) w)
    (maskD ((FnV.fixed c).call n.lo) n)
  have a (j : N M) (x : Real M) : stage W 0 j x ↔ Banned (f j) x := by
    constructor
    · rintro ⟨w,t,v,r⟩
      exact e _ _ t x ⟨w,(d _ _).mp v,r⟩
    rintro ⟨w,z,r⟩
    obtain ⟨y,rfl⟩ := l j w z
    exact ⟨_,by rw [Cyl,lo_tab]; exact refl _,(d _ _).mpr (by rw [Cyl,lo_tab]; exact z),r⟩
  refine ⟨W,fun j w => ⟨fun t => ?_,?_⟩,fun x => ?_⟩
  · obtain ⟨x,rfl⟩ := l j w t
    exact ⟨x,rfl,(a j x).mpr ⟨_,t,own _ _⟩⟩
  · rintro ⟨x,rfl,z⟩
    obtain ⟨w,v,p⟩ := (a j x).mp z
    obtain ⟨y,rfl⟩ := l j w v
    rw [← cyl_eq (agreeCyl p)]
    exact v
  rw [covered,u]
  exact exists_congr (fun i => a i x)

theorem rounded_reaches {k a : N M} (l : FloorAt U (S k) a) :
    ∃ n, Reaches U 0 (S k) (pred a) n := by
  rcases casesN a with rfl|⟨j,rfl⟩
  · exact ⟨0,by unfold Reaches; rw [pred0,zero_stretch]; exact zle _⟩
  rw [pred_s]
  exact floor_hit (fun t => nlt (cancel_stretch (l _ _ t)) (next _))

theorem rounded_tail {k a m n : N M} (h : Reaches U 0 (S k) (pred a) m)
    (c : Cap U (S k) (S a)) :
    Local n (Tail U 0 m n) ∧ stretch (size (Tail U 0 m n) n) k ≤ pow n := by
  rcases total m n with l|l
  · refine ⟨tailL U 0 l,?_⟩
    have q : stretch (pred a) n ≤ stretch (size (stage U 0 m) n) (S k) := by
      obtain ⟨t,rfl⟩ := apart l
      rw [size_scale (stageR _ _ _) (stageL _ _ _),stretch_swap,stretch_assoc]
      exact stretch_mono t h
    have r : charge U 0 n = plus (size (stage U 0 m) n) (size (Tail U 0 m n) n) := by
      apply size_add (T:=stage U 0 n) (stageR _ _ _) (tailR _ _ _ _)
        ((stageL _ _ _).upward l) (fun _ x y => y.2 x)
      intro x
      exact ⟨fun v => if z : stage U 0 m x then .inl z else .inr ⟨v,z⟩,
        fun v => v.elim (stage_mono l x) And.left⟩
    have z : S a ≤ plus (pred a) (S 1) := by
      rw [show (1 : N M) = S 0 from rfl,ps,ps,p0]
      rcases casesN a with rfl|⟨j,rfl⟩
      · rw [pred0]; exact .inr (next _)
      rw [pred_s]; exact refl _
    have t := ll (c n) (stretch_mono n z)
    rw [r,stretch_add,stretch_add] at t
    have e := drop_add (ll (monoL _ q) t)
    apply cancel_stretch (n:=1)
    rw [← stretch_assoc,show (1:N M) = S 0 from rfl,ps,p0]
    rw [show pow n = stretch 1 n from rfl,stretch_swap,stretch_s 1,stretch_zero]
    rw [show plus (1:N M) 1 = S 1 from by rw [show (1:N M) = S 0 from rfl,ps,p0]]
    exact e
  have z : ∀ x, ¬Tail U 0 m n x := fun x a => a.2 (stage_mono (le_of_lt l) x a.1)
  refine ⟨fun x _ _ w => (z x w).elim,?_⟩
  have w : size (Tail U 0 m n) n = 0 :=
    (Card.zero (P:=slice (Tail U 0 m n) n) (fun _ ⟨x,_,a⟩ => z x a)).value
  rw [w,zero_stretch]
  exact zle _

def Layers (M : Model.{u}) (G : M.obj) (f d : Fn M) :=
  ∀ i, ∃ W : Real M, (∀ n, ExactMask (f (cp i n)) n (stage W 0 n)) ∧
    (∀ x, OpenAt W 0 x ↔ OpenAt (entry M G i) 0 x) ∧ Cap W (S i) 1 ∧
    ∀ k, FloorAt W k (d (cp i k)) ∧ Cap W k (S (d (cp i k)))

theorem layers_of_test (t : SchnorrTest b G) :
    ∃ f d : Fn M, Computes (bit b) f ∧ Computes (bit b) d ∧ Layers M G f d := by
  obtain ⟨c,⟨f,h,u⟩,d,y,r⟩ := t
  refine ⟨f,d,h,y,fun i => ?_⟩
  obtain ⟨l,e,z⟩ := u i
  have v : Inside (fun n => f (cp i n)) :=
    (h.ap ((Computes.kon i).pair Computes.ident)).1
  obtain ⟨W,a,w⟩ := normalize v l e z
  refine ⟨W,a,w,cap_mono (fun x => (w x).mp) (c i),fun k => ?_⟩
  exact ⟨fun j u e => (r i k).1 _ _ (cap_mono (fun x => (w x).mpr) e),
    cap_mono (fun x => (w x).mp) (r i k).2⟩

end IU8113
