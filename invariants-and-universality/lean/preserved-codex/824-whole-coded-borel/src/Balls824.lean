import MaskBank824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824.Degree
open Relative Game Indexed Approx
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {C Q V S T p f W E d q : M.obj}

open Syntax
variable {A p₀ : M.obj}
def ballF (w z o d p q k i : Nat) :=
  someQ (both (openF (w+1) (d+1) 0 (k+1)) (.all (.imp (mapGraph 0 (w+2) (d+2))
    (.imp (neg (equiv (eventF (w+2) (z+2) (o+2) (d+2) (p+2) 0)
      (outF (w+2) (z+2) (o+2) (d+2) (q+2) 0 (i+2))))
       (coversF (w+2) (d+2) 1 0)))))

include h
theorem ball_ok (v : Nat → M.obj) (w z o d p q k i : Nat)
    (a : v w = M.omega) (b : v z = M.empty) (c : v o = M.one) (e : v d = M.two)
    (rp : real M (v p)) (rq : real M (v q)) :
    (ballF w z o d p q k i).holds M.mem v ↔ closeBit M (v q) (v p) (v k) (v i) := by
  rw [ballF,some_ok]
  refine exists_congr fun U => ?_
  rw [both_ok,open_ok h (push U v) (w+1) (d+1) 0 (k+1) a e,all_ok]
  refine and_congr Iff.rfl (forall_congr' fun x => ?_)
  let s := push x (push U v)
  simp only [imp_ok,mapGraph_ok h,push,a,e]
  refine imp_congr_right fun rx => ?_
  rw [neg_ok,equiv_ok,event_ok h s (w+2) (z+2) (o+2) (d+2) (p+2) 0 a b c e rp rx,
    out_ok h s (w+2) (z+2) (o+2) (d+2) (q+2) 0 (i+2) a b c e rq rx,
    covers_ok h s (w+2) (d+2) 1 0 a e rx]
  rfl

theorem ball_graph (cq : code M q) (a : ∀ p, M.mem p A → code M p) :
    ∃ G, ∀ j p, M.atPair G j p ↔ nat M j ∧ M.mem p A ∧
      ∃ k i, idx M k i j ∧ closeBit M q p k i := by
  let v := push M.omega (push M.empty (push M.one (push M.two (push q fun _ => A))))
  let f := someQ (someQ (both (ord 2 1 0)
    (both (.mem 1 3) (both (.mem 0 8) (someQ (someQ (both (Syntax.index 5 1 0 3)
      (ballF 5 6 7 8 2 9 1 0))))))))
  obtain ⟨G,g⟩ := h.separation f v (prodBound M M.omega A)
  refine ⟨G,?_⟩
  intro j p
  rw [Sets.atPair,g]
  simp only [f,some_ok,both_ok,ord_ok _ h,mem_ok,push,v]
  have y (u : M.mem p A) (k i) :=
    ball_ok h (push i (push k (push p (push j (push (M.ordered j p) v)))))
      5 6 7 8 2 9 1 0 rfl rfl rfl rfl (a _ u).1 cq.1
  have x (k i) := index_ok h (push i (push k (push p (push j (push (M.ordered j p) v)))))
    5 1 0 3 rfl
  constructor
  · rintro ⟨_,_,_,e,r,s,k,i,b,t⟩
    obtain ⟨rfl,rfl⟩ := h.ordered_inj e
    exact ⟨r,s,k,i,(x _ _).mp b,(y s _ _).mp t⟩
  · rintro ⟨r,s,k,i,b,t⟩
    exact ⟨bounded_pair h r s,j,p,rfl,r,s,k,i,(x _ _).mpr b,(y s _ _).mpr t⟩
end Brief824.Degree
