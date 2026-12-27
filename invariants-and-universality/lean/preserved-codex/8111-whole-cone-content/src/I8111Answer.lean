import I8111Shelter

/-! Play the defensive announcement and read the actual False reply. A failure would itself be an auxiliary goal in the defense. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.One
universe u
variable {M : Model.{u}}
open Classical Phase Reachability
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T : Tree M} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}
variable {E K V' Z : M.obj}


def offer (T : Tree M) (k : N M) (H f : M.obj) :=
  snoc (read M (inverseGraph T k) (cut f (ask k))) (ask k)
    (M.ordered (read M f (ask k).v) (guardTree T k H f))

def response (T : Tree M) (P : M.obj) (k : N M) (E f : M.obj) :=
  let w := offer T k (goal T P k E) f
  snoc w (reply k) (read M E w)

theorem offerD (T : Tree M) (k : N M) (a : V C u) (b : V C v) :
    V C (fun i => offer T k (u i) (v i)) :=
  snocD ((V.const (inverseGraph T k)).rd (cutD b (Num.const _))) (Num.const _)
    ((b.rd (V.const _)).ord (guardD T k a b))

theorem responseCode (T : Tree M) (P : M.obj) (k : N M) (a : V C u) (b : V C v) :
    V C (fun i => response T P k (u i) (v i)) :=
  let w := offerD T k (goalD T P k a) b
  snocD w (Num.const _) (a.rd w)

theorem offered (c : ClosedPayoff T P) (a : M.mem f T.nodes) (e : depth T f = reply k)
    (out : ¬ M.mem f (zone T H)) :
    let w := offer T k H f
    Run T P k (reply k) w ∧ plain w (reply k) = f ∧ carried T w (reply k) = guardTree T k H f := by
  have l : ask k ≤ depth T f := by rw [e]; exact le_of_lt (earlier k)
  have h := T.closed _ a _ l
  have b := (slice_iff T (ask k) _).mpr ⟨h,by rw [dcut a l]; exact refl _⟩
  have j := fixing c k
  let z := read M (inverseGraph T k) (cut f (ask k))
  have r := (arena_iff c k z).mp ((slice_iff _ _ _).mp (j.backward.2 _ b)).1
  rw [j.length _ b,dcut a l] at r
  have p : plain z (ask k) = cut f (ask k) := (project_read r).symm.trans (j.left _ b)
  have u := finite_node (T:=T) a
  rw [e] at u
  have t := u.2 _ (earlier k)
  have g : snoc (plain z (ask k)) (ask k) (read M f (ask k).v) = f := by
    rw [p]
    exact (u.split (sub_of_le (refl (S (ask k))))).symm.trans u.cut_self
  have q := guard_second a e out (initial a l)
  have rule : Rule T P k (ask k) (carried T z (ask k))
      (snoc (plain z (ask k)) (ask k) (read M f (ask k).v)) (guardTree T k H f) := by
    rw [g,rule_ask,r.before (refl _) (refl _),p]
    exact ⟨(mem_res _ _ _ _).mpr ⟨a,.inl (initial a l)⟩,q⟩
  refine ⟨r.append t rule,?_,?_⟩
  · exact (plain_snoc r.1 t q.1.sub).trans g
  change carried T (snoc z (ask k) (M.ordered _ _)) (S (ask k)) = _
  rw [carried_s,snoc_last,snd_pair]

theorem successful (v : Legal (arena c k) False (finish k).v E)
    (a : M.mem f T.nodes) (e : depth T f = reply k) (out : ¬M.mem f (zone T (goal T P k E))) :
    let w := offer T k (goal T P k E) f
    let y := response T P k E f
    Response T P k E y ∧ plain y (finish k) = snoc f (reply k) (raw M E w) ∧
      OptionAt T f (raw M E w) ∧
      Success T P (guardTree T k (goal T P k E) f) (plain y (finish k)) (carried T y (finish k)) := by
  let w := offer T k (goal T P k E) f
  let y := response T P k E f
  obtain ⟨r,p,q⟩ := offered c a e out
  have len : depth (arena c k) w = reply k := r.1.length
  have m : M.mem w (turns (arena c k) False (finish k).v) := by
    rw [turns_iff,len]
    exact ⟨r.node,reply_turn _,later _⟩
  have z := v.1.2 _ m
  have node := v.2 _ m
  rw [len] at node
  have l : depth (arena c k) y = finish k := (r.1.snoc_map z).length
  have t := (arena_iff c k y).mp node
  rw [l] at t
  have resp : Response T P k E y := by
    refine ⟨t,?_⟩
    change read M (snoc w (reply k) (read M E w)) _ = read M E (cut (snoc w (reply k) (read M E w)) _)
    rw [snoc_last,r.1.drop_snoc z]
  have rule := (t.2 (reply k) (later k)).1
  have ag : Agrees y w (reply k) := fun i h => by rw [← cut_get _ h]; exact congrArg (fun z => read M z i.v) (r.1.drop_snoc z)
  rw [agree_carried ag T (refl _),q,rule_reply] at rule
  have pl : plain y (finish k) = snoc f (reply k) (raw M E w) := by
    obtain ⟨x,R,b,d,u⟩ := (letter T _).mp z
    change plain (snoc w (reply k) (read M E w)) (S (reply k)) = _
    rw [Phase.raw,u,fst_pair,plain_snoc r.1 b d,p]
  have opt : OptionAt T f (raw M E w) := by
    have g := t.projected (refl _)
    rw [pl] at g
    obtain ⟨x,R,b,_,u⟩ := (letter T _).mp z
    exact ⟨by rw [Phase.raw,u,fst_pair]; exact b,by rw [e]; exact g⟩
  refine ⟨resp,pl,opt,rule.2.resolve_left ?_⟩
  rintro ⟨b,bq,x,_,eq⟩
  have u := res_sub _ _ _ _ ((Positive.defense_iff _ _ _ _ _ _).mp bq).1
  have h : M.mem b (goal T P k E) := (goal_iff _ _ _ _ _).mpr ⟨u,y,resp,x,eq⟩
  have ge : reply k ≤ depth T b :=
    ll (le_of_lt (later k)) (by rw [← t.length (refl _)]; exact x.1)
  exact no_goal_in_guard bq ge (fun _ m => ((goal_iff _ _ _ _ _).mp m).1) h

end IU8111DC.TreeGame.Challenge.One
