import Target
import SunCycle

theorem wishpool_solution : wishpool_target_prop := by
  intro n positive neTwo _
  exact SunCycle.all_cycles n positive neTwo
