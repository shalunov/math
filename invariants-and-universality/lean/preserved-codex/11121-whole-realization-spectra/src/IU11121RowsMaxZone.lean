import IU11121RowsEventSelection
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem constant_measurable (sig : Sigma V.toSets i b) (mz : V.mem z y) (c : V.obj) :
    ∃ h, Meas V.toSets i b y c h := by
  obtain ⟨T,hT⟩ := V.relate i y (V.env z) (fun s => s 1 = s 2) (by sets16410)
  obtain ⟨h,mh,read⟩ := select hT (fun _ _ => ⟨z,mz,rfl⟩)
  have val (x) (mx : V.mem x i) : V.app h x = z := read x mx
  refine ⟨h,mh,fun a _ => ?_⟩
  by_cases m : V.mem z a
  · exact ⟨i,sig.2.1,fun x => (and_iff_left_of_imp fun mx => by rw [val _ mx]; exact m).symm⟩
  exact ⟨V.empty,sigma_empty sig,fun x => iff_of_false (V.laws.empty_spec x)
    (fun h => m (val x h.1 ▸ h.2))⟩

theorem selector_event (sig : Sigma V.toSets i b) (prod : Product V.toSets i b y c p d)
    (mh : Meas V.toSets i b y c h) (ma : V.mem a d) :
    ∃ s, V.mem s b ∧ ∀ x, V.mem x s ↔ V.mem x i ∧ V.atPair a x (V.app h x) := by
  obtain ⟨g,point⟩ := graph_point prod.1 mh.1
  obtain ⟨s,ms,pre⟩ := (graph_observation sig prod mh point).2 _ ma
  exact ⟨_,ms,fun x => (pre x).trans (and_congr_right fun mx => by rw [point.2 _ mx]; rfl)⟩

theorem maximal_zone (pr : Probability V.toSets i b μ) (mf : V.Map f i y)
    (a c : V.obj) :
    ∃ r h, V.mem r b ∧ Part V i b μ y c f h r ∧ OnEvent V a r h ∧
      ∀ s g, V.mem s b → Part V i b μ y c f g s → OnEvent V a s g →
        Disjoint V.toSets s r → V.app μ s = V.empty := by
  obtain ⟨D,hD⟩ := V.cut b
    (push i (push b (push μ (push y (push c (push f (push a (V.env V.empty))))))))
    (fun s => ∃ h, EventPart V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) h (s 8))
    (by apply D.some;exact dEventPart V 2 3 4 5 6 7 8 1 0 9)
  have read (e) : V.mem e D ↔ V.mem e b ∧ ∃ h, EventPart V i b μ y c f a e h V.empty := hD _
  have sub : V.sub D b := fun _ m => ((read _).mp m).1
  have cl : UnionClosed V b D := by
    refine ⟨sub,?_,?_⟩
    · obtain ⟨x,mx⟩ := inhabited_of_ne (V := V) (show i ≠ V.empty from fun h =>
        probability_full pr ((congrArg (V.app μ) h).trans pr.2.2.2.1))
      obtain ⟨g,mg⟩ := constant_measurable pr.1 (mf.2 _ mx).1 c
      have em := sigma_empty pr.1
      refine (read _).mpr ⟨em,_,(event_part_iff pr mf em).mpr ⟨⟨mg,?_⟩,?_⟩⟩
      · exact fun _ _ sm _ => by rw [empty_bound (V := V) sm,pr.2.2.2.1]
      exact fun _ m => (V.laws.empty_spec _ m).elim
    intro q s mq un
    have mb := codomain mq sub
    exact (read _).mpr ⟨pr.1.2.2.2 _ _ mb un,
      event_parts_union pr mf mb un (fun _ m => ((read _).mp (mq.2 _ m).1).2)⟩
  obtain ⟨r,mr,top⟩ := maximal_event pr cl
  obtain ⟨mb,h,mh⟩ := (read _).mp mr
  obtain ⟨part,inside⟩ := (event_part_iff pr mf mb).mp mh
  exact ⟨_,_,mb,part,inside,fun s g ms k t =>
    maximal_off pr cl mr top ((read _).mpr ⟨ms,_,(event_part_iff pr mf ms).mpr ⟨k,t⟩⟩)⟩

end
end IU11121.Spectra.FreshRows
