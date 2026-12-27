import IU8101PRun
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R E W O ν μ F x t : M.obj} {h : N M}

def route (M : Model.{u}) (X Dm ν W O x F : M.obj) (k i : N M) :=
  iter k (walk M X Dm ν W O x F) i

theorem routeN (X Dm ν W O x F : M.obj) (k : N M) {i : Γ → N M} (d : Num A i) :
    Num A (fun z => route M X Dm ν W O x F k (i z)) :=
  Num.iter (s:=fun _ => walk M X Dm ν W O x F) (Num.const k) d
    (walk_step _ _ _ _ _ _ _ (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

theorem route_spec (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (m : ProductLaw M X Dm μ M.omega ν) (w : Delta M X Dm W O)
    (f : Lists M X Dm E F) (b : M.mem x (Part M X M.omega)) (y : q M X E M.omega x = t)
    (u : Passing M X Dm E ν W O t h) {k : N M} (v : Live M X ν W x F h k) :
    let r := route M X Dm ν W O x F k
    (∀ i : N M, i ≤ lo (r i) ∧ Move M X Dm ν W O x F (r i) (r (S i))) ∧
    ∀ i j : N M, i ≤ j → lo (r i) ≤ lo (r j) ∧
      rest M (initial M (lo (r i)).v) (node M x F (r j)) = node M x F (r i) := by
  let r := route M X Dm ν W O x F k
  have st := @walk_step M X Dm ν W O x F
  have q (i : N M) : r (S i) = walk M X Dm ν W O x F i (r i) := iter_succ _ st _
  have j : r 0 = k := iter_zero _ st
  let P := fun i => i ≤ lo (r i) ∧ Live M X ν W x F h (r i)
  have d : D (base M) (fun z => P (asN M z)) := by
    have i := Num.norm (V.root M)
    exact (i.le (routeN X Dm ν W O x F k i).lo).and (liveD X ν W x F h (routeN _ _ _ _ _ _ _ k i))
  have z : P 0 := by unfold P;rw [j];exact ⟨zle _,v⟩
  have l (i : N M) (a : P i) : Move M X Dm ν W O x F (r i) (r (S i)) := by
    rw [q]
    exact walk_move ad p s m w f b y u a.2 i
  have step (i : N M) (a : P i) : P (S i) := by
    have e := l i a
    exact ⟨Sle.mpr (llt a.1 e.1),ll a.2.1 (Or.inr e.1),((tapeMeet_spec _ _ _).mp e.2.2).2⟩
  have g := D.ind (r:=P) d z step
  have mv (i : N M) := l i (g i)
  refine ⟨fun i => ⟨(g i).1,mv i⟩,?_⟩
  let Q := fun j => ∀ i : N M, i ≤ j → lo (r i) ≤ lo (r j) ∧
    rest M (initial M (lo (r i)).v) (node M x F (r j)) = node M x F (r i)
  have e : D (base M) (fun z => Q (asN M z)) := by
    apply D.allN
    have i := Num.norm (V.last (base M))
    have a := (Num.norm (V.root M)).up
    have o := routeN X Dm ν W O x F k i
    have t' := routeN X Dm ν W O x F k a
    exact (i.le a).imp ((o.lo.le t'.lo).and
      ((restV (prefixV o.lo.v) (vNode x F t')).eq (vNode x F o)))
  have refl (i : N M) : rest M (initial M (lo (r i)).v) (node M x F (r i)) = node M x F (r i) :=
    On.ext (rest_spec _ _ _).1 ((mem_part _ _ _ _).mp (listed f b y _).1).1 (rest_spec _ _ _).2
  have zero : Q 0 := by
    intro i hi
    rcases hi with rfl|h'
    · exact ⟨.inl rfl,refl _⟩
    exact (lt0 _ h').elim
  have nextQ (j : N M) (ih : Q j) : Q (S j) := by
    intro i hi
    rcases hi with rfl|hi
    · exact ⟨.inl rfl,refl _⟩
    obtain ⟨a',b'⟩ := ih i (ltS.mp hi)
    exact ⟨ll a' (.inr (mv j).1),by
      rw [←rest_rest (prefix_mono a'),(mv j).2.1,b']⟩
  exact fun i j' hi => D.ind (r:=Q) e zero nextQ j' i hi

theorem realize_good (ad : AD M) (c : CBER M X Dm C R E) (s : Supplied M X Dm μ)
    (m : ProductLaw M X Dm μ M.omega ν) (w : Delta M X Dm W O)
    (ht : M.mem t (Q M X E M.omega)) (u : Passing M X Dm E ν W O t h)
    {r : M.obj} (goodHead : M.mem r (good M X (initial M h.v) ν W))
    (eq : q M X E (initial M h.v) r = rest M (initial M h.v) t) :
    ∃ z, M.mem z (Part M X M.omega) ∧ q M X E M.omega z = t ∧ rest M (initial M h.v) z = r ∧ M.mem z W := by
  obtain ⟨x,F,b,y,f⟩ := lists_for ad c ht
  obtain ⟨k,v,q⟩ := locate f b y ((good_spec _ _ _ _ _).mp goodHead).1 eq
  let g := route M X Dm ν W O x F k
  let a := fun i => lo (g i)
  let z := fun i => node M x F (g i)
  have j : Live M X ν W x F h k := by rw [Live,v,q];exact ⟨Or.inl rfl,goodHead⟩
  obtain ⟨step,co⟩ := route_spec ad c.codes s m w f b y u j
  have k0 : g 0 = k := iter_zero _ (walk_step _ _ _ _ _ _ _)
  have av (i : N M) : i ≤ a i := (step i).1
  have d (i : N M) := listed f b y (g i)
  let Z := tab M M.omega fun i => read M (z (S (asN M i))) i
  have aZ := tab_spec M.omega ((vNode x F (routeN X Dm ν W O x F k
    (Num.norm (V.root M)).s)).rd (V.root M))
  have rd (i : N M) : read M Z i.v = read M (z (S i)) i.v := by
    unfold Z z g
    rw [aZ.2 _ i.ok,asN_v]
  have lt (i : N M) : M.mem i.v (initial M (a (S i)).v) :=
    (lt_prefix _ _).mpr (Sle.mp (av _))
  have zmem : M.mem Z (Part M X M.omega) := by
    refine (mem_part _ _ _ _).mpr ⟨aZ.1,fun i hi => ?_⟩
    rw [rd ⟨i,hi⟩]
    exact ((mem_part _ _ _ _).mp (d _).1).2 _ (lt ⟨i,hi⟩)
  have zq : FO.q M X E M.omega Z = t := by
    apply On.ext (q_spec _ _ _ _ _).1 ((mem_Q _ _ _ _ _).mp ht).1
    intro i hi
    let l : N M := ⟨i,hi⟩
    have r' := congrArg (fun p => read M p i) (d (S l)).2
    rw [(q_spec _ _ _ _ _).2 _ (lt l),(rest_spec _ _ _).2 _ (lt l)] at r'
    rw [(q_spec _ _ _ _ _).2 _ hi,rd l]
    exact r'
  have ar (i : N M) : rest M (initial M (a i).v) Z = z i := by
    apply On.ext (rest_spec _ _ _).1 ((mem_part _ _ _ _).mp (d i).1).1
    intro t' ht'
    let l : N M := ⟨t',prefix_sub _ _ ht'⟩
    rw [(rest_spec _ _ _).2 _ ht',rd l]
    have agree (m n : N M) (b' : m ≤ n) (u' : M.mem t' (initial M (a m).v)) :
        read M (z n) t' = read M (z m) t' := by
      have h' : rest M (initial M (a m).v) (z n) = z m := (co m n b').2
      rw [←h',(rest_spec _ _ _).2 _ u']
    rcases total i (S l) with j'|j'
    · exact (agree i _ j' ht')
    exact (agree _ i (.inr j') (lt l)).symm
  refine ⟨Z,zmem,zq,?_,(w.2.2.2.2 Z).mpr ?_⟩
  · have t' := ar 0
    unfold a z at t'; rwa [k0,v,q] at t'
  intro i
  have nextBox : M.mem (z (S i)) (boxes M X Dm (initial M (a (S i)).v) (read M O (a i).v)) :=
    ((tapeMeet_spec _ _ _).mp (step i).2.2.2).1
  exact w.2.2.2.1 i (a i) (av i) _ (boxes_inside c.codes (prefix_sub _) zmem
    (by rw [ar];exact nextBox))

end IU8101.FO.Probability
