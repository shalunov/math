import IU11121RankBounds
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

theorem reverse_lex (alg : Algebra V V.omega x b) (r : V.obj) :
    ∃ a, V.mem a b ∧ ∀ z, V.mem z a ↔ V.mem z x ∧ LexBit V r z := by
  obtain ⟨T,hT⟩ := V.relate V.omega b (push x (V.env r))
    (fun z => ∀ t, V.mem t (z 1) ↔ V.mem t (z 2) ∧ FirstBit V (z 3) t (z 0))
    (by unfold FirstBit; treeCode V)
  obtain ⟨p,mp,hp⟩ := select hT (by
    intro n hn
    obtain ⟨a,ha⟩ := V.cut x (push r (V.env n)) (fun w => FirstBit V (w 1) (w 0) (w 2))
      (by unfold FirstBit; treeCode V)
    have read (z) : V.mem z a ↔ V.mem z x ∧ FirstBit V r z n := ha z
    refine ⟨a,local_event alg ⟨fun _ h => ((read _).mp h).1,_,omega_init (V.laws.infinity.1.2 _ hn),?_⟩,read⟩
    intro u v hu hv eq
    rw [read,read,and_iff_right hu,and_iff_right hv]
    exact ⟨fun h => close_right h (fun z hz y => eq z y hz),
      fun h => close_right h (fun z hz y => (eq _ y hz).symm)⟩)
  obtain ⟨a,ha,ua⟩ := union_event (V := V) alg.2.1 mp
  refine ⟨a,ha,fun z => (ua z).trans ?_⟩
  constructor
  · rintro ⟨n,hn,m⟩
    obtain ⟨zx,e⟩ := (hp _ hn z).mp m
    exact ⟨zx,n,hn,e⟩
  · rintro ⟨zx,n,hn,e⟩
    exact ⟨n,hn,(hp _ hn z).mpr ⟨zx,e⟩⟩

theorem initial_event (alg : Algebra V V.omega x b) (ax : V.sub a x)
    (down : ∀ r s, V.mem r a → V.mem s x → LexBit V s r → V.mem s a) : V.mem a b := by
  by_cases ne : a = V.empty
  · rw [ne]; exact event_empty alg
  obtain ⟨z,zx,ap,top⟩ := lex_boundary alg.1 ax (inhabited_of_ne (V := V) ne) V.empty
  have earlier (s) (sx : V.mem s x) (h : LexBit V s z) : V.mem s a := by
    obtain ⟨n,hn,bef⟩ := h
    obtain ⟨r,ra,eq⟩ := ap _ (V.laws.infinity.1.2 _ hn)
    exact down _ _ ra sx ⟨n,hn,close_right bef eq⟩
  have mz := (alg.1 _).mp zx
  by_cases m : V.mem z a
  · obtain ⟨d,hd,rev⟩ := reverse_lex alg z
    apply alg.2.1.2.2.1 _ _ _ alg.2.1.2.1 hd
    intro s
    refine ⟨fun l => ⟨ax _ l,fun e => (top _ l).1 rfl ((rev _).mp e).2⟩,?_⟩
    rintro ⟨sx,no⟩
    rcases lex_cases ((alg.1 _).mp sx) mz with rfl|l|l
    · exact m
    · exact earlier s sx l
    exact (no ((rev _).mpr ⟨sx,l⟩)).elim
  obtain ⟨d,hd,lo⟩ := lower_bits alg z
  have eq : d = a := by
    apply V.laws.ext
    intro s
    rw [lo]
    refine ⟨fun l => earlier s l.1 l.2,fun l => ⟨ax _ l,?_⟩⟩
    exact ((lex_cases ((alg.1 _).mp (ax _ l)) mz).resolve_left (fun e => m (e ▸ l))).resolve_right
      ((top _ l).1 rfl)
  rwa [← eq]

variable (P : Data V V.omega x b c f g) (rank : Ranks V x b g l)
include P rank

theorem rank_uniform (ct : Cut V.toSets t) (tx : V.sub t (V.app g x)) :
    ∃ a, V.mem a b ∧ V.app g a = t ∧
      ∀ r, V.mem r a ↔ V.mem r x ∧ LT V.toSets (V.app l r) t := by
  obtain ⟨_,ml⟩ := rank.1
  obtain ⟨a,ha⟩ := V.cut x (push l (V.env t)) (fun s =>
    ∃ v, V.atPair (s 1) (s 0) v ∧ V.sub v (s 2) ∧ v ≠ s 2) (by sets16410)
  have read (r) : V.mem r a ↔ V.mem r x ∧ LT V.toSets (V.app l r) t := by
    refine (ha _).trans (and_congr_right fun h => ?_)
    exact ⟨fun ⟨_,e,q⟩ => (map_at ml e).symm ▸ q,fun q => ⟨_,(ml.2 _ h).2,q⟩⟩
  have ab : V.mem a b := by
    apply initial_event P.alg (fun _ h => ((read _).mp h).1)
    intro r s ra sx lt
    obtain ⟨rx,sub,no⟩ := (read _).mp ra
    have h := rank_mono P rank sx rx lt
    exact (read s).mpr ⟨sx,join_sub (V := V) h sub,fun eq =>
      no (sub_eq (V := V) sub (eq ▸ h))⟩
  refine ⟨a,ab,sub_eq (V := V) (rank_upper P rank ab ct fun _ m => ((read _).mp m).2.1)
    (rank_lower P rank ab ct tx ?_),read⟩
  intro r hr no
  rcases cut_total ct (rank_cut P rank hr) with h|h
  · exact h
  by_cases e : V.app l r = t
  · rw [e]; exact fun _ h => h
  exact (no ((read r).mpr ⟨hr,h,e⟩)).elim

theorem rank_atomless (ct : Cut V.toSets t) (tx : V.sub t (V.app g x))
    (ha : V.mem a b) (fibre : ∀ r, V.mem r a → V.app l r = t) : V.app g a = V.empty := by
  obtain ⟨d,hd,eq,rd⟩ := rank_uniform P rank ct tx
  obtain ⟨s,hs,un⟩ := event_cup P.alg hd ha
  have low := rank_upper P rank hs ct (fun r m =>
    ((un _).mp m).elim (fun h => ((rd _).mp h).2.1) (fun h => by rw [fibre _ h]; exact fun _ k => k))
  have dis : Disjoint V.toSets d a := fun r m h => ((rd _).mp m).2.2 (fibre _ h)
  have add := P.additive hd ha dis un
  have nil := P.cut (event_empty P.alg)
  rw [P.empty] at nil
  apply empty_bound (V := V)
  apply reflect_sub (P.cut ha) nil 1
  intro m hm
  have q := (sum_grid (P.cut hd) (P.cut ha) (P.cut hs) add hm).1
  have e := idx_mono (P.cut hs) ct hm low
  rw [eq] at q
  rw [idx_zero V hm nil,zero_add]
  grind only

end
end IU11121.ProductSpace
