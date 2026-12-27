import IU332Bits
open IU16410 IU823FO IU311Internal
noncomputable section
namespace IU332AD
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

/-- Internally finite paths, including length zero. -/
def Path (M : Model.{u}) (h F x y : M.obj) :=
  ∃ n : N M, ∃ f, On M (S n).v f ∧ read M f M.empty = x ∧ read M f n.v = y ∧
    (∀ j : N M, j ≤ n → M.mem (read M f j.v) F) ∧
    ∀ j : N M, j < n → Edge M h (read M f j.v) (read M f (S j).v)

variable {Y h F x y z : M.obj}
theorem edge_symm (host : Host M Y h) (hx : M.mem x Y) (hy : M.mem y Y)
    (edge : Edge M h x y) : Edge M h y x := by
  have d := fun e => edge.1 (host.2.1 _ _ hx hy e)
  have p := first_spec (host.2.2 x hx) (host.2.2 y hy) d
  have q := first_spec (host.2.2 y hy) (host.2.2 x hx) (Ne.symm d)
  refine ⟨Ne.symm edge.1,?_⟩
  rw [first_unique q p.symm]
  exact edge.2.symm

theorem path_zero (h : M.obj) (m : M.mem x F) : Path M h F x x := by
  refine ⟨0,unary M x,(unary_spec _).1,(unary_spec _).2 _ (iz M),
    (unary_spec _).2 _ (iz M),fun j l => ?_,fun _ e => (lt0 _ e).elim⟩
  rw [(unary_spec _).2 _ (ltS.mpr l)]
  exact m

theorem path_more (p : Path M h F x y) (mz : M.mem z F) (edge : Edge M h y z) :
    Path M h F x z := by
  obtain ⟨n,f,_,a,b,inside,step⟩ := p
  obtain ⟨g,on,eq⟩ := map_exists (S (S n)).v
    (f:=fun i => if M.mem i (S n).v then read M f i else z) (by adfo)
  have old (i : N M) (l : i ≤ n) : read M g i.v = read M f i.v :=
    (eq _ (ltS.mpr (le_of_lt (ltS.mpr l)))).trans (ite_eq_left (ltS.mpr l))
  have top : read M g (S n).v = z :=
    (eq _ (next _)).trans (ite_eq_right (ir (S n)))
  refine ⟨S n,g,on,(old 0 (zle n)).trans a,top,?_,?_⟩
  · intro j l
    rcases l with rfl|e
    · rw [top]; exact mz
    · rw [old _ (ltS.mp e)]; exact inside _ (ltS.mp e)
  intro j l
  rw [old _ (ltS.mp l)]
  rcases ltS.mp l with rfl|k
  · rw [top,b]; exact edge
  · rw [old _ (Sle.mpr k)]; exact step _ k

theorem reach_path (hx : M.mem x F) : Reach M h F x y ↔ Path M h F x y := by
  constructor
  · intro r
    obtain ⟨B,b⟩ := sep F (p:=Path M h F x) (by unfold Path; layerfo)
    refine ((b _).mp (r.2 B ((b _).mpr ⟨hx,path_zero _ hx⟩) ?_)).2
    exact fun u v _ mv bu edge => (b v).mpr ⟨mv,path_more ((b u).mp bu).2 mv edge⟩
  · rintro ⟨n,f,_,a,b,inside,step⟩
    subst y
    refine ⟨inside n (refl _),fun U hx' closed => ?_⟩
    have go : ∀ i : N M, i ≤ n → M.mem (read M f i.v) U := by
      apply D.ind (r:=fun i => i ≤ n → M.mem (read M f i.v) U)
      · adfo
      · exact fun _ => a.symm ▸ hx'
      · intro i ih le
        have k := Sle.mp le
        exact closed _ _ (inside _ (.inr k)) (inside _ le) (ih (.inr k)) (step i k)
    exact go n (refl _)

theorem bit_paths (h F : M.obj) (n : N M) :
    bit M h F n ↔ ∃ x, M.mem x F ∧ Size M (Path M h F x) (S (S (S (ev n)))) := by
  refine exists_congr fun x => and_congr_right fun hx => ?_
  have e : Reach M h F x = Path M h F x := funext fun _ => propext (reach_path hx)
  rw [e]
  rfl

end IU332AD
