import LeastPredecessor.Internal.Majority
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {e g : N M}

def hit (e : N M) (B G : Real M) (k : N M) (z : Real M) :=
  ∃ h, trial e B G k h z

def atom (e : N M) (B G : Real M) (z : Real M) :=
  Runs e (join B z) G

theorem hit_stages (e : N M) (B G : Real M) :
    Stages (join B G) (trial e B G) := by
  constructor
  · exact trialL e B G
  · exact fun _ _ _ le _ r => writes.grow r le
  exact writesPC e ((Digits.fixed (join_l B G)).weave (Digits.word ident.right.right))
    ident.right.left ident.left (Digits.fixed (join_r B G))

theorem hit_code (e : N M) (B G : Real M) :
    ∃ U, TLe U (join B G) ∧ (∀ k z, OpenAt U k z ↔ hit e B G k z) ∧
      ∀ k h z, stage U k h z ↔ trial e B G k h z := by
  obtain ⟨U,u,_,v⟩ := (hit_stages e B G).realize
  refine ⟨U,u,fun k z => ?_,v⟩
  rw [covered]
  exact exists_congr fun h => v _ _ _

theorem atom_iff : atom e B G r ↔ ∀ k, hit e B G k r := by
  constructor
  · exact fun p k => Runs.prefix p k
  intro h i v
  obtain ⟨t,p⟩ := h (S i)
  obtain ⟨u,_,hu,q⟩ := p i (next _)
  exact ⟨fun z => out_deterministic ⟨u,hu,q⟩ z,fun eq => ⟨u,hu,eq ▸ q⟩⟩

/-- All deadlines, all internal precisions, and every sufficiently long prefix.
    This strong form allows a shared deadline to be chosen afterwards. -/
theorem mass_vanishes (e : N M) (u : ¬TLe G B) (l : N M) :
    ∃ m, ∀ k, m ≤ k → ∀ h, stretch (size (trial e B G k h) h) l < pow h := by
  apply Classical.byContradiction
  intro hn
  apply u
  apply majority_reduction (e:=e) (l:=l)
  intro m
  apply Classical.byContradiction
  intro hm
  apply hn
  refine ⟨m,fun k le h => ?_⟩
  apply (total _ _).resolve_left
  intro big
  exact hm ⟨h,ll big (stretch_mono l (size_mono (trialR _ _ _ _ _) (trialR _ _ _ _ _) h
    (fun _ p i v => p i (tll v le))))⟩

theorem hit_thin (e : N M) (u : ¬ TLe G B) (l : N M) :
    ∃ m, ∀ k, m ≤ k → Thin (hit e B G k) l := by
  obtain ⟨m,h⟩ := mass_vanishes e u l
  refine ⟨m,fun k le => ?_⟩
  have a : Stages (join B G) (fun _ t => trial e B G k t) :=
    ⟨fun _ => trialL _ _ _ _,fun _ _ _ a _ p => writes.grow p a,
      (hit_stages e B G).check (kon k) ident.right.left ident.right.right⟩
  obtain ⟨U,_,_,eq⟩ := a.realize
  refine ⟨U,(bound_iff U l).mpr ?_,fun z ⟨t,p⟩ => stage_open _ ((eq l t z).mpr p)⟩
  intro t
  change stretch (size (stage U l t) t) l ≤ pow t
  rw [show stage U l t = trial e B G k t from funext fun z => propext (eq _ _ z)]
  exact .inr (h _ le t)

theorem atom_null (e : N M) (u : ¬ TLe G B) (l : N M) : Thin (atom e B G) l := by
  obtain ⟨m,h⟩ := hit_thin e u l
  exact (h m (refl _)).sub (fun _ a => atom_iff.mp a m)

theorem atom_reduces (u : ¬Thin (atom e B G) l) : TLe G B :=
  Classical.byContradiction fun h => u (atom_null e h l)

def request (G : Real M) (k h : N M) := cp h (Cyl G k)

theorem request_event (e : N M) (B G : Real M) (k h : N M) :
    event e B (request G k h) = trial e B G k h := by
  funext z
  apply propext
  unfold event request trial
  rw [lo_cp,hi_cp,show lo (Cyl G k) = k from lo_tab _ _]
  exact ⟨fun p => p.change (flip (sample_agrees _ _)),fun p => p.change (sample_agrees _ _)⟩

theorem request_paid (p : trial e B G k h s)
    (v : stretch (size (trial e B G k h) h) l < pow h) :
    paid e B l (request G k h) s := by
  unfold paid cheap
  rw [request_event,show lo (request G k h) = h from lo_cp _ _]
  exact ⟨v,p⟩

/-- Pointwise input to the sample-localization step. The order of quantifiers
    keeps the reverse deadline independent of the final forward bound. -/
theorem samples_eventually (hw : InCyl r w) (v : Runs d (input A G r) V)
    (z : Runs g (input A G r) s) (rev : Runs e (input A V s) G)
    (hn : ¬ TLe G (join A V)) (l : N M) :
    ∃ m, ∀ k, m ≤ k → ∃ b, ∀ h, b ≤ h → ∃ t, ∀ n, t ≤ n →
      pieces e d g A G w l (request G k h) n r := by
  obtain ⟨m,small⟩ := mass_vanishes e hn l
  refine ⟨m,fun k le => ?_⟩
  obtain ⟨b,p⟩ := rev.prefix k
  refine ⟨b,fun h f => ?_⟩
  have a := request_paid (e:=e) (B:=join A V) (G:=G) (s:=s) (p.grow f) (small _ le h)
  obtain ⟨t,ht⟩ := certified_sample hw v z a
  exact ⟨t,fun _ l => pieces_grow l ht⟩

theorem sample_count (w t : N M) :
    size (fun r => InCyl r w) (plus t (lo w)) = pow t := by
  have r : Region M (fun r => InCyl r w) := fun a => inCylD a (Num.const _)
  have a : Local (lo w) (fun r => InCyl r w) := fun _ _ h u => u.transfer h
  have one : size (fun r => InCyl r w) (lo w) = 1 := by
    apply Card.value
    apply Card.one (a:=Cyl (sample w) (lo w))
    exact fun _ => ⟨fun ⟨_,h,t⟩ => h.trans (cyl_eq (InCyl.same t (sample_mem _))),
      fun e => ⟨_,e,sample_mem _⟩⟩
  rw [comm,size_scale r a,one]
  rfl

/-- Specialization to a canonical address for every actual prefix of G. -/
theorem search_success
    (h : enough e d g A G w (plus n (S (Cyl G j))) (request G k v) t) :
    ∃ p, Machine.Smallest (valid e d g A w n (Cyl G j)) p ∧
      ∀ y, InCyl y (hi p) → Agree G y j := by
  have lvl : Level (lo (Cyl G j)) (Cyl G j) := by
    rw [show lo (Cyl G j) = j from lo_tab _ _]
    exact ⟨_,rfl⟩
  obtain ⟨p,a⟩ := success lvl (own G j) (by rw [request,hi_cp]; exact own _ _) h
  exact ⟨p,a,fun y b => agreeCyl (extends_word a b).1⟩

end LeastPredecessor.Internal
