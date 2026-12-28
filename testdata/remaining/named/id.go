package named

func Id(x int) int      { return x }
func Use(x int) int     { return Id(x) }
func Default(x int) int { return Id(x) }
