import IU11121Maximal
/-! The least tower is linearly ordered. Consequently every nonempty
internal family with a least element and chain unions has a maximal member. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}

theorem sub_eq (h : V.sub x y) (k : V.sub y x) : x = y :=
  V.laws.ext _ _ fun z => ⟨h z,k z⟩

theorem least_line (m : V.Map f g g) (up : ∀ w, V.mem w g → V.sub w (V.app f w))
    (lo : ∀ w, V.mem w g → V.sub a w) (tg : V.sub t g) (ht : Tower V a f t)
    (least : ∀ d, Tower V a f d → V.sub t d) : Line V t := by
  obtain ⟨B,q⟩ := V.cut t (push t (V.env f)) (fun e =>
    ∀ y z, V.mem y (e 1) → V.sub y (e 0) → ¬ y = e 0 → V.atPair (e 2) y z → V.sub z (e 0))
    (by sets16410)
  let P := fun x => ∀ y, V.mem y t → V.sub y x → y ≠ x → V.sub (V.app f y) x
  have read (x) : V.mem x B ↔ V.mem x t ∧ P x := by
    refine (q x).trans (and_congr_right fun _ => ⟨?_,?_⟩)
    · exact fun h y hy yx ne => h y _ hy yx ne (m.2 y (tg y hy)).2
    · exact fun h y z hy yx ne e => map_at m e ▸ h y hy yx ne
  have closed : Tower V a f B := by
    refine ⟨(read _).mpr ⟨ht.1,fun z h za ne =>
      (ne (sub_eq (V := V) za (lo _ (tg _ h)))).elim⟩,?_,?_⟩
    · intro x z hx e
      obtain ⟨xt,p⟩ := (read _).mp hx
      refine (read _).mpr ⟨ht.2.1 _ _ xt e,?_⟩
      rw [← map_at m e]
      intro y yt yz ne
      have yx := (connected (V := V) m up lo tg ht least xt p _ yt).resolve_right
        (fun zy => ne (sub_eq (V := V) yz zy))
      by_cases eq : y = x
      · subst y
        exact fun _ h => h
      · exact join_sub (V := V) (p _ yt yx eq) (up _ (tg _ xt))
    · intro c x cb line ne sup
      have ct : V.sub c t := fun z h => ((read z).mp (cb _ h)).1
      refine (read _).mpr ⟨ht.2.2 _ _ ct line ne sup,?_⟩
      intro y yt yx n
      have bad : ¬ ∀ z, V.mem z c → V.sub z y := fun all => n (sub_eq (V := V) yx (sup_le sup all))
      obtain ⟨z,hz,no⟩ := not_forall.mp bad |>.imp fun _ => not_imp.mp
      obtain ⟨zt,pz⟩ := (read _).mp (cb _ hz)
      have yz := (connected (V := V) m up lo tg ht least zt pz _ yt).resolve_right
        (fun h => no (join_sub (V := V) (up _ (tg _ zt)) h))
      exact join_sub (V := V) (pz _ yt yz (fun e => no (fun _ h => e.symm ▸ h))) (le_sup sup hz)
  intro x y xt yt
  rcases connected (V := V) m up lo tg ht least xt ((read _).mp (least _ closed _ xt)).2 _ yt with h|h
  · exact .inr h
  · exact .inl (join_sub (V := V) (up _ (tg _ xt)) h)

theorem maximal (ga : V.mem a g) (lo : ∀ w, V.mem w g → V.sub a w)
    (sup : ∀ c, V.sub c g → Line V c → (∃ z, V.mem z c) → V.mem (V.sUnion c) g) :
    ∃ m, V.mem m g ∧ ∀ w, V.mem w g → V.sub m w → w = m := by
  by_contra bad
  obtain ⟨R,h⟩ := V.relate g g (V.env g)
    (fun z => V.sub (z 0) (z 1) ∧ ¬ z 1 = z 0) (by sets16410)
  obtain ⟨f,m,e⟩ := select h (by
    intro x hx
    by_contra no
    exact bad ⟨x,hx,fun y hy xy => Classical.byContradiction fun ne => no ⟨y,hy,xy,ne⟩⟩)
  have up (w) (hw : V.mem w g) : V.sub w (V.app f w) := (e w hw).1
  obtain ⟨T,t⟩ := V.cut g (push a (V.env f))
    (fun s => ∀ d, Tower V (s 1) (s 2) d → V.mem (s 0) d)
    (by unfold Tower Line Sup; sets16410)
  have get (x) : V.mem x T ↔ V.mem x g ∧ ∀ d, Tower V a f d → V.mem x d := t x
  have tg : V.sub T g := fun z h => ((get z).mp h).1
  have least (d) (hd : Tower V a f d) : V.sub T d := fun z hz => ((get z).mp hz).2 _ hd
  have ht : Tower V a f T := by
    refine ⟨(get _).mpr ⟨ga,fun _ h => h.1⟩,?_,?_⟩
    · intro x y xt q
      exact (get _).mpr ⟨(pair_domain m q).2,fun d hd => hd.2.1 _ _ (least d hd _ xt) q⟩
    · intro c y ct line ne hy
      have eq := V.laws.ext y (V.sUnion c) fun z => (hy z).trans (V.laws.union_spec c z).symm
      exact (get _).mpr ⟨eq.symm ▸ sup c (join_sub (V := V) ct tg) line ne,fun d hd =>
        hd.2.2 c y (join_sub (V := V) ct (least _ hd)) line ne hy⟩
  have line := least_line (V := V) m up lo tg ht least
  have top := ht.2.2 T _ (fun _ h => h) line ⟨a,ht.1⟩ (sup_rule V T)
  have htop := tg _ top
  have ft := ht.2.1 _ _ top (m.2 _ htop).2
  exact (e _ htop).2 (sub_eq (V := V) (le_sup (sup_rule V T) ft) (up _ htop))

end IU11121.ProductSpace
